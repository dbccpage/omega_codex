import Gln.ArtinConjecture.AllFields.BaseChange.Main.InitialPointDefs
import Gln.ArtinConjecture.AllFields.BaseChange.IntersectionLength.LocalRing
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.UnitsKummerClasses
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.ZetaChangeOfLevel
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.TwoTowers
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.Torus
import Gln.ArtinConjecture.AllFields.Monodromy.InitialPointLemmas
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.FibreTangentSpace.Derivatives
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFieldsProofs.TowerLinkDeterminant
open ArtinSoluble Iwasawa ArtinAllFields ArtinAllFields.Fld ArtinAllFields.BaseChange₃
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {S : F.Lev} {A : Type} [CommRing A] {ψ ξ η : F.G → ℤ_[p]}

theorem hom_out {η : F.G → A} (h : η ∈ S.homs A) (g : F.G) : η (S.out (S.toCl g)) = η g := by
  obtain ⟨f, hf⟩ := S.mem_homs_iff.1 h
  rw [hf, hf g, S.toCl_out]

theorem bar_mem (h : η ∈ S.homs ℤ_[p]) : bar η ∈ S.homs (ZMod p) :=
  ⟨fun g g' => by simp only [bar, h.1, map_add], fun g hg => by simp only [bar, h.2 g hg, map_zero]⟩

theorem isAdd_out (h : η ∈ S.homs ℤ_[p]) : IsAdd (p := p) (η ∘ S.out) :=
  ⟨(Lev.isFn_of_mem h).continuous, fun a b => by
    obtain ⟨a, rfl⟩ := toCl_surjective F.G S.set a
    obtain ⟨b, rfl⟩ := toCl_surjective F.G S.set b
    simp only [Function.comp_apply]
    rw [← map_mul, hom_out h, hom_out h, hom_out h, h.1]⟩

theorem comp_hom {η : F.G → A} (h : η ∈ S.homs A) (v : S.primes) :
    ∃ φ : S.H →* Multiplicative A, ∀ x, comp S η v x = (φ x).toAdd := by
  obtain ⟨f, hf⟩ := S.mem_homs_iff.1 h
  refine ⟨f.comp (S.art.toMonoidHom.comp (S.part {v}).toMonoidHom), fun x => ?_⟩
  rw [comp, hf, S.toCl_out]
  rfl

theorem comp_torsion (h : η ∈ S.homs ℤ_[p]) (v : S.primes) {x : S.H} (hx : IsOfFinOrder x) : comp S η v x = 0 := by
  obtain ⟨φ, hφ⟩ := comp_hom h v
  obtain ⟨n, hn, e⟩ := isOfFinOrder_iff_pow_eq_one.1 hx
  have := congrArg (fun y => (φ y).toAdd) e
  simp only [map_pow, map_one, toAdd_pow, toAdd_one, smul_eq_zero] at this
  rw [hφ]
  exact this.resolve_left hn.ne'

theorem comp_pow {η : F.G → ZMod p} (h : η ∈ S.homs (ZMod p)) (v : S.primes) (x : S.H) : comp S η v (x ^ p) = 0 := by
  obtain ⟨φ, hφ⟩ := comp_hom h v
  rw [hφ, map_pow, toAdd_pow]
  simp

theorem hom_zero {η : F.G → A} (h : η ∈ S.homs A) : η 1 = 0 := by simpa using h.1 1 1

theorem hom_inv {η : F.G → A} (h : η ∈ S.homs A) (g : F.G) : η g⁻¹ = -η g :=
  eq_neg_of_add_eq_zero_left (by rw [← h.1, inv_mul_cancel, hom_zero h])

theorem hom_pow {η : F.G → A} (h : η ∈ S.homs A) (g : F.G) (n : ℕ) : η (g ^ n) = n * η g := by
  induction n with
  | zero => simp [hom_zero h]
  | succ n ih => rw [pow_succ, h.1, ih]; push_cast; ring

theorem exists_loc (v : S.primes) (x : S.H) : ∃ g : F.G, ↑g ∈ v.1.place.D ∧ S.part {v} x = S.loc v.1.place g := by
  obtain ⟨g, hg⟩ := toCl_surjective _ _ (S.proj v x)
  refine ⟨⟨g, g.2.2⟩, g.2.1, S.ext_proj fun u => ?_⟩
  rw [S.loc_place, cl_coe, hg, S.proj_part]
  by_cases e : u = v
  · subst e; rw [if_pos (Set.mem_singleton u), S.proj_incl]
  · rw [if_neg (mt Set.mem_singleton_iff.1 e), S.proj_incl_of_ne (Subtype.coe_ne_coe.2 e)]

theorem comp_eq (v : S.primes) (x : S.H) :
    ∃ g : F.G, ↑g ∈ v.1.place.D ∧ ∀ {η : F.G → A}, η ∈ S.homs A → comp S η v x = η g := by
  obtain ⟨g, hg, e⟩ := exists_loc v x
  exact ⟨g, hg, fun h => by rw [comp, e, S.artin_loc (S.mem_primes.1 v.2) g hg, hom_out h]⟩

theorem part_loc (v : S.primes) (w : Place p) (a : 𝔾 p) :
    S.part {v} (S.loc w a) = if F.prime w = v.1 then S.loc w a else 1 := by
  refine S.ext_proj fun u => ?_
  rw [S.proj_part]
  by_cases e : u = v
  · subst e
    rw [if_pos (Set.mem_singleton u)]
    split_ifs with h
    · rfl
    · rw [Lev.loc, S.proj_incl_of_ne (Ne.symm h), map_one]
  · rw [if_neg (mt Set.mem_singleton_iff.1 e)]
    split_ifs with h
    · rw [Lev.loc, S.proj_incl_of_ne fun k => e (Subtype.ext (k.trans h))]
    · rw [map_one]

theorem loc_mem_nrm {η : F.G → A} (h : η ∈ S.homs A) {w : Place p} (hw : w ∈ S) (g : F.G) (hg : ↑g ∈ w.D) (h0 : η g = 0) :
    S.loc w g ∈ nrm S η := fun v => by
  rw [comp, part_loc]
  split_ifs
  · rw [S.artin_loc hw g hg, hom_out h, h0]
  · rw [map_one, ← map_one S.toCl, hom_out h]
    simpa using h.1 1 1

theorem span_class (h : IsTowerLayer S ψ ξ) (φ : S.LevelClassGroup →* Multiplicative (ZMod p))
    (hφ : ∀ x ∈ nrm S (bar ψ) ∩ nrm S (bar ξ), φ (S.art x) = 1) :
    ∃ a b : ZMod p, ∀ g : F.G, (φ (S.toCl g)).toAdd = a * bar ψ g + b * bar ξ g := by
  let η : F.G → ZMod p := fun g => (φ (S.toCl g)).toAdd
  have hη : η ∈ S.homs (ZMod p) := S.mem_homs_iff.2 ⟨φ, fun _ => rfl⟩
  have kill : ∀ w ∈ S, ∀ g : F.G, ↑g ∈ w.D → bar ψ g = 0 → bar ξ g = 0 → η g = 0 := fun w hw g hg h1 h2 => by
    have := hφ _ ⟨loc_mem_nrm (bar_mem h.hom) hw g hg h1, loc_mem_nrm (bar_mem h.hom') hw g hg h2⟩
    rw [S.artin_loc hw g hg] at this
    exact congrArg Multiplicative.toAdd this
  obtain ⟨a, b, e⟩ := h.span η hη fun w hw => by
    by_cases hv : Van ψ w
    · exact ⟨0, 0, fun g hg => by
        simpa using kill w hw g hg (by simp [bar, hv g hg]) (by simp [bar, h.split w hw hv g hg])⟩
    obtain ⟨g1, d1, e1, e1'⟩ := h.onto w hw hv 1 0
    obtain ⟨g2, d2, e2, e2'⟩ := h.onto w hw hv 0 1
    refine ⟨η g1, η g2, fun g hg => ?_⟩
    have k1 : bar ψ g1 = 1 ∧ bar ξ g1 = 0 := by simp [bar, e1, e1']
    have k2 : bar ψ g2 = 0 ∧ bar ξ g2 = 1 := by simp [bar, e2, e2']
    obtain ⟨g4, d4, e4, e4', e4''⟩ : ∃ g4 : F.G, ↑g4 ∈ w.D ∧ bar ψ g4 = bar ψ g ∧ bar ξ g4 = bar ξ g ∧ η g4 = bar ψ g * η g1 + bar ξ g * η g2 :=
      ⟨g1 ^ (bar ψ g).val * g2 ^ (bar ξ g).val, mul_mem (pow_mem d1 _) (pow_mem d2 _),
        by simp [hom_pow (bar_mem h.hom), (bar_mem h.hom).1, k1, k2],
        by simp [hom_pow (bar_mem h.hom'), (bar_mem h.hom').1, k1, k2], by simp [hom_pow hη, hη.1]⟩
    have := kill w hw (g * g4⁻¹) (mul_mem hg (inv_mem d4)) (by simp [(bar_mem h.hom).1, hom_inv (bar_mem h.hom), e4])
      (by simp [(bar_mem h.hom').1, hom_inv (bar_mem h.hom'), e4'])
    rw [hη.1, hom_inv hη, add_neg_eq_zero, e4''] at this
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, this]
    ring
  exact ⟨a, b, fun g => by simpa using congrFun e g⟩

def clMap (S : F.Lev) (le : F' ≤ F) : (S.above le).LevelClassGroup →ₜ* S.LevelClassGroup := Cl.map le le_rfl

theorem clMap_toCl (le : F' ≤ F) (g : F'.G) : clMap S le ((S.above le).toCl g) = S.toCl (Fld.res le g) :=
  ((congrArg _ (cl_coe g).symm).trans (Cl.map_cl (K := F.G) (L := F'.G) le (le_refl S.set) g.2)).trans (cl_coe (Fld.res le g))

theorem clMap_art_eq_art_mapH (le : F' ≤ F) (a : (S.above le).H) :
    clMap S le ((S.above le).art a) = S.art ((S.above le).mapH S le a) := (Lev.art_mapH_eq_map_art (S := S) (S.above le) le rfl a).symm

theorem res_out (hη : η ∈ S.homs ℤ_[p]) (le : F' ≤ F) (c : (S.above le).LevelClassGroup) :
    η (Fld.res le ((S.above le).out c)) = η (S.out (clMap S le c)) := by
  conv_rhs => rw [← (S.above le).toCl_out c, clMap_toCl, hom_out hη]

theorem isFn_res (hη : η ∈ S.homs ℤ_[p]) (le : F' ≤ F) : (S.above le).IsFn (η ∘ Fld.res le) := by
  refine ⟨⟨fun c => η (S.out (clMap S le c)), ?_⟩, funext fun g => ?_⟩
  · exact (Lev.isFn_of_mem hη).continuous.comp (clMap S le).continuous
  · exact ((congrArg (η ∘ S.out) (clMap_toCl le g)).trans (hom_out hη _)).symm

theorem map_norm_int (hη : η ∈ S.homs ℤ_[p]) (le : F' ≤ F) {R : Type} [CommRing R] [PComplete p R] (y : Pt ℤ_[p] S.LevelClassGroup R)
    (μ : (S.above le).Λ) :
    y (BaseChange₃.norm S le ((S.above le).int ((Pt.univ ℤ_[p] (S.above le).LevelClassGroup).taylor μ) (η ∘ Fld.res le))) =
      measureIntegral (y.taylor (BaseChange₃.norm S le μ)) (η ∘ S.out) := by
  let φ : (S.above le).LevelClassGroup →ₜ* S.LevelClassGroup := clMap S le
  have e : y.taylor (BaseChange₃.norm S le μ) = push R φ ((y.pull φ).taylor μ) := RingHom.congr_fun (Pt.taylor_pull y φ) μ
  rw [e, moment_push (Lev.isFn_of_mem hη).continuous]
  show y.pull φ _ = _
  rw [Lev.map_int _ (isFn_res hη le), ← Pt.taylor_apply]
  exact congrArg _ (funext (res_out hη le))

theorem mapH_part {ψ' : F'.G → ℤ_[p]} (h : IsTwin S ψ ξ) (l : IsLayer ψ 1 ψ') (v : S.primes) (v' : (S.above l.le).primes)
    (e : F.prime v'.1.place = v.1) (hv : ¬ Van ψ v'.1.place) (a : (S.above l.le).H) :
    (S.above l.le).mapH S l.le ((S.above l.le).part {v'} a) = S.part {v} ((S.above l.le).mapH S l.le a) := by
  have hw' : v'.1.place ∈ S := (S.above l.le).mem_primes.1 v'.2
  refine (S.above l.le).eq_of_loc (((S.above l.le).mapH S l.le).comp ((S.above l.le).part {v'}))
    ((S.part {v}).comp ((S.above l.le).mapH S l.le)) (fun u hu c hc => ?_) a
  rw [ContinuousMonoidHom.comp_toFun, ContinuousMonoidHom.comp_toFun, part_loc, (S.above l.le).levelNormHom_loc _ _ hu hc.2, part_loc]
  by_cases k : F'.prime u = v'.1
  · have k' : F.prime u = v.1 := by
      rw [← e, ← k, ← F'.mover_smul, F.prime_smul (l.le (F'.mover_mem u))]
    rw [if_pos k, if_pos k', (S.above l.le).levelNormHom_loc _ _ hu hc.2]
  rw [if_neg k, map_one, if_neg]
  intro k'
  refine k ?_
  obtain ⟨g, hg, rfl⟩ := F.prime_eq_iff.1 (k'.trans e.symm)
  obtain ⟨d, hd, hd1, -⟩ := h.onto _ hw' hv (ψ ⟨g, hg⟩) 0
  have hm : g * (d : 𝔾 p)⁻¹ ∈ F'.G := (l.mem_iff (⟨g, hg⟩ * d⁻¹)).2 (by simp [h.hom.1, hom_inv h.hom, hd1])
  refine Eq.trans ?_ (F'.prime_place v'.1)
  rw [F'.prime_eq_iff]
  exact ⟨_, hm, by rw [mul_smul, Place.mem_D.1 (inv_mem hd)]⟩

theorem mem_nrm_layer {ψ' : F'.G → ℤ_[p]} (h : IsTwin S ψ ξ) (l : IsLayer ψ 1 ψ') {a : (S.above l.le).H}
    (ha : IsOfFinOrder ((S.above l.le).mapH S l.le a)) :
    a ∈ nrm _ (bar ψ') ∩ nrm _ (bar (ξ ∘ Fld.res l.le)) := by
  have key : ∀ v', ψ' ((S.above l.le).out ((S.above l.le).art ((S.above l.le).part {v'} a))) = 0 ∧
      ξ (Fld.res l.le ((S.above l.le).out ((S.above l.le).art ((S.above l.le).part {v'} a)))) = 0 := fun v' => by
    have hw' : v'.1.place ∈ S := (S.above l.le).mem_primes.1 v'.2
    suffices ψ (Fld.res l.le ((S.above l.le).out ((S.above l.le).art ((S.above l.le).part {v'} a)))) = 0 ∧
        ξ (Fld.res l.le ((S.above l.le).out ((S.above l.le).art ((S.above l.le).part {v'} a)))) = 0 from
      ⟨(mul_eq_zero.1 ((l.eq _).trans this.1)).resolve_left (pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne p))), this.2⟩
    rw [res_out h.hom, res_out h.hom']
    by_cases hv : Van ψ v'.1.place
    · obtain ⟨g, hg, e⟩ := exists_loc v' a
      rw [e, (S.above l.le).artin_loc ((S.above l.le).mem_primes.1 v'.2) g hg, clMap_toCl, hom_out h.hom, hom_out h.hom']
      exact ⟨hv _ hg, h.split _ hw' hv _ hg⟩
    · let v : S.primes := ⟨F.prime v'.1.place, S.prime_mem_primes.2 hw'⟩
      rw [clMap_art_eq_art_mapH, mapH_part h l v v' rfl hv]
      exact ⟨comp_torsion h.hom v ha, comp_torsion h.hom' v ha⟩
  exact ⟨fun v' => by rw [comp, bar, (key v').1, map_zero], fun v' => by rw [comp, bar, Function.comp_apply, (key v').2, map_zero]⟩

end ArtinAllFieldsProofs.TowerLinkDeterminant
