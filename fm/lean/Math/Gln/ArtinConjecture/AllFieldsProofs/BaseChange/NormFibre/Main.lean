import Gln.ArtinConjecture.AllFields.BaseChange.Main.InitialPointDefs
import Gln.ArtinConjecture.AllFields.BaseChange.IntersectionLength.Main
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.UnitsKummerClasses
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.ZetaChangeOfLevel
import Gln.ArtinConjecture.AllFields.BaseChange.SelmerClasses.Main
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.Torus
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.TwoTowers
import Gln.ArtinConjecture.AllFields.Monodromy.Lemmas
import Gln.ArtinConjecture.AllFields.Monodromy.InitialPointLemmas
import Gln.ArtinConjecture.AllFields.Monodromy.PointsAndMoments
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.NormFibre.LinearCuts
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.LinearFormCutsDescent
open ArtinSoluble Iwasawa IsLocalRing ArtinAllFields ArtinAllFields.BaseChange₃ ArtinAllFields.BaseChange₃.CutAux
open Fld
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {S : F.Lev} {ψ ξ : F.G → ℤ_[p]} {ψ' : F'.G → ℤ_[p]}
  {n : ℕ} {w₀ : Place p} {𝔭 : Ideal S.Λ}

theorem homs_pow {η : F.G → ℤ_[p]} (h : η ∈ S.homs ℤ_[p]) (g : F.G) (k : ℕ) : η (g ^ k) = k * η g := by
  induction k with
  | zero =>
    have := h.1 1 1
    rw [mul_one, left_eq_add] at this
    simpa using this
  | succ k ih => rw [pow_succ, h.1, ih]; push_cast; ring

theorem exists_classHom_of_mem_homs (h : ψ ∈ S.homs ℤ_[p]) : ∃ f : S.LevelClassGroup →* Multiplicative ℤ_[p], (∀ g, ψ g = (f (S.toCl g)).toAdd) ∧
    ∀ v a, comp S ψ v a = (f (S.art (S.part {v} a))).toAdd := by
  obtain ⟨f, hf⟩ := S.mem_homs_iff.1 h
  exact ⟨f, hf, fun v a => by rw [comp, hf, Lev.toCl_out]⟩

theorem part_finOrder {a : S.H} {v : S.primes} (h : IsOfFinOrder (S.proj v a)) : IsOfFinOrder (S.part {v} a) := by
  classical
  obtain ⟨k, hk, e⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨k, hk, S.ext_proj fun u => ?_⟩
  rw [map_pow, map_one, S.proj_part]
  split_ifs with hu
  · cases Set.mem_singleton_iff.1 hu; exact e
  · exact one_pow k

theorem nul_subset_nrm (h : ψ ∈ S.homs ℤ_[p]) : torsionUniformiserSubgroup S ψ ⊆ nrm S ψ := by
  intro a ha v
  obtain ⟨f, -, hc⟩ := exists_classHom_of_mem_homs h
  rcases ha v with hv | ⟨-, -, hv⟩
  · rw [hc]; exact toAdd_eq_zero_of_finOrder (f.comp S.art.toMonoidHom) (part_finOrder hv)
  · exact hv

theorem eq_prod_part (a : S.H) : a = ∏ v : S.primes, S.part {v} a := by
  classical
  refine S.ext_proj fun u => ?_
  rw [map_prod, Finset.prod_eq_single u (fun v _ hv => ?_) (by simp)]
  · rw [S.proj_part]; simp
  · rw [S.proj_part]; simp [hv.symm]

theorem map_art_eq_one_of_comp_eq_zero {η : F.G → ℤ_[p]} (h : η ∈ S.homs ℤ_[p]) {f : S.LevelClassGroup →* Multiplicative ℤ_[p]} (hf : ∀ g, η g = (f (S.toCl g)).toAdd)
    {a : S.H} (ha : ∀ v, comp S η v a = 0) : f (S.art a) = 1 := by
  conv_lhs => rw [eq_prod_part a]
  rw [map_prod, map_prod]
  refine Finset.prod_eq_one fun v _ => Multiplicative.toAdd.injective ?_
  rw [toAdd_one, ← ha v, comp, hf, Lev.toCl_out]

theorem comp_van {η : F.G → ℤ_[p]} (h : η ∈ S.homs ℤ_[p]) {v : S.primes} (hv : Van η v.1.place) (b : S.H) :
    comp S η v b = 0 := by
  classical
  obtain ⟨f, hf, hc⟩ := exists_classHom_of_mem_homs h
  let π : S.H →* Multiplicative ℤ_[p] := f.comp (S.art.toMonoidHom.comp (S.part {v}).toMonoidHom)
  obtain ⟨a, ha, rfl⟩ := S.exists_prod_loc b
  show _ = (0 : ℤ_[p])
  rw [hc, show f (S.art (S.part {v} (∏ u : S.primes, S.loc u.1.place (a u)))) = π (∏ u : S.primes, S.loc u.1.place (a u)) from rfl,
    map_prod, toAdd_prod]
  refine Finset.sum_eq_zero fun u _ => ?_
  obtain ⟨g, hg⟩ : ∃ g : F.G, (g : 𝔾 p) = a u ∨ S.loc u.1.place (a u) = 1 := by
    by_cases hu : a u ∈ F.G
    · exact ⟨⟨a u, hu⟩, .inl rfl⟩
    · exact ⟨1, .inr (S.loc_of_not_mem_D fun hm => hu hm.2)⟩
  rcases hg with hg | hg
  · show (f (S.art (S.part {v} (S.loc u.1.place (a u))))).toAdd = 0
    rw [← hg, ← hc, comp_loc h _ (hg ▸ (ha u).1), F.prime_place]
    split_ifs with e
    · exact hv g (by rw [e, hg]; exact (ha u).1)
    · rfl
  · rw [hg, map_one, toAdd_one]

theorem bar_ne_zero (h : IsTowerLayer S ψ ξ) : bar ψ ≠ 0 := fun e => by
  obtain ⟨w, hw, -, hv⟩ := h.v₀
  obtain ⟨g, -, hg, -⟩ := h.onto w hw hv 1 0
  have := congrFun e g
  simp [bar, hg] at this

theorem toCl_pow_mem (h : IsTowerLayer S ψ ξ) (l : IsLayer ψ n ψ') (g : F.G) :
    ∃ hg : (g : 𝔾 p) ^ p ^ n ∈ F'.G, Cl.map l.le (le_refl S.set) ((S.above l.le).toCl ⟨_, hg⟩) = S.toCl g ^ p ^ n := by
  have hg : (g : 𝔾 p) ^ p ^ n ∈ F'.G := by
    have := (l.mem_iff (g ^ p ^ n)).2 (by rw [homs_pow h.hom]; exact Dvd.intro _ (by push_cast; rfl))
    simpa using this
  refine ⟨hg, ?_⟩
  show Cl.map _ _ (toCl F'.G S.set _) = _
  rw [← cl_coe, Cl.map_cl _ _ hg, ← map_pow, ← SubgroupClass.coe_pow g]
  exact cl_coe _

theorem rank_le (h : IsTowerLayer S ψ ξ) {r : ℕ} (η : Fin r → F.G → ℤ_[p]) (hη : ∀ i, η i ∈ S.homs ℤ_[p])
    (hind : LinearIndependent ℤ_[p] η) (hk : ∀ i, ∀ a ∈ torsionUniformiserSubgroup S ψ, η i (S.out (S.art a)) = 0) :
    r ≤ splitRank S ψ + 1 := by
  classical
  have hfull := h.large.toFull
  have : Module.Finite ℤ_[p] (S.homs ℤ_[p]) := S.finite_homs_of inferInstance
  let ι := {v : S.primes // v.1.place.IsDeep F.G ∧ ¬ Van ψ v.1.place}
  choose g hgD hgψ hgξ using fun v : ι => h.onto v.1.1.place (S.mem_primes.1 v.1.2) v.2.2 0 1
  let z : ι → S.H := fun v => S.loc v.1.1.place (g v)
  have hzS : ∀ v : ι, S.art (z v) = S.toCl (g v) := fun v => S.artin_loc (S.mem_primes.1 v.1.2) (g v) (hgD v)
  have hzp : ∀ (v : ι) (u : S.primes), u ≠ v.1 → S.proj u (z v) = 1 := fun v u hu => by
    simp only [z, S.loc_place]
    exact S.proj_incl_of_ne (fun e => hu (Subtype.ext e)) _
  have hz : ∀ v, z v ∈ torsionUniformiserSubgroup S ψ := fun v u => by
    by_cases hu : u = v.1
    · subst hu
      refine .inr ⟨v.2.1, v.2.2, ?_⟩
      rw [comp_loc h.hom _ (hgD v)]
      simp [hgψ]
    · exact .inl (by rw [hzp v u hu]; exact IsOfFinOrder.one)
  let Φ : S.homs ℤ_[p] →ₗ[ℤ_[p]] (ι → ℤ_[p]) :=
    (LinearMap.funLeft ℤ_[p] ℤ_[p] g) ∘ₗ (S.homs ℤ_[p]).subtype
  obtain ⟨φ, hφ⟩ := IsFiniteZpModule.exists_lift (p := p) z
  have key : ∀ c : ι → ℤ_[p], (∀ θ : S.homs ℤ_[p], ∑ v, c v * Φ θ v = 0) → c = 0 := by
    intro c hc
    have lin : ∀ (π : S.H →* Multiplicative ℤ_[p]) (w : ι → ℤ_[p]),
        (π (φ (.ofAdd w))).toAdd = ∑ v, w v * (π (z v)).toAdd := by
      intro π w
      let q : Multiplicative (ι → ℤ_[p]) →* Multiplicative ℤ_[p] := .mk'
        (fun w => .ofAdd (∑ v, w.toAdd v * (π (z v)).toAdd)) fun a b =>
          Multiplicative.toAdd.injective (by simp [add_mul, Finset.sum_add_distrib])
      have : (⟨π.comp φ.toMonoidHom, IsFiniteZpModule.continuous _⟩ : Multiplicative (ι → ℤ_[p]) →ₜ* _) = ⟨q, IsFiniteZpModule.continuous _⟩ :=
        IsFiniteZpModule.pi_ext fun j => Multiplicative.toAdd.injective
          (show (π (φ _)).toAdd = ∑ v, (Pi.single j 1 : ι → ℤ_[p]) v * _ by rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp)]; simp [hφ])
      exact congrArg Multiplicative.toAdd (DFunLike.congr_fun this (.ofAdd w))
    set a := φ (.ofAdd c) with ha
    have hfin : IsOfFinOrder (S.art a) := by
      obtain ⟨d, e, he⟩ := IsFiniteZpModule.exists_equiv (p := p) S.LevelClassGroup
      let π : Fin d → S.LevelClassGroup →* Multiplicative ℤ_[p] := fun i =>
        ((IsFiniteZpModule.coord i).toMonoidHom.comp (MonoidHom.snd _ _)).comp e.toMulEquiv.toMonoidHom
      have h0 : ∀ i, ((e (S.art a)).2).toAdd i = 0 := by
        intro i
        show (π i (S.art a)).toAdd = 0
        rw [show π i (S.art a) = ((π i).comp S.art.toMonoidHom) a from rfl, ha, lin]
        have := hc ⟨fun x => (π i (S.toCl x)).toAdd, S.mem_homs_iff.2 ⟨π i, fun _ => rfl⟩⟩
        simpa [Φ, LinearMap.funLeft, hzS] using this
      have h2 : e (S.art a) = ((e (S.art a)).1, 1) := Prod.ext rfl (Multiplicative.toAdd.injective (funext h0))
      rw [← e.symm_apply_apply (S.art a), h2, he]
      exact (e (S.art a)).1.2
    obtain ⟨k, hk, hak⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
    have hcomp : ∀ v : S.primes, IsOfFinOrder (S.proj v (a ^ k)) ∨ v.1.place.IsDeep F.G ∧ ¬ Van ψ v.1.place := by
      intro u
      by_cases hu : u.1.place.IsDeep F.G ∧ ¬ Van ψ u.1.place
      · exact .inr hu
      · refine .inl ?_
        have : (S.proj u).comp φ = 1 := IsFiniteZpModule.pi_ext fun j => by
          show S.proj u (φ _) = 1
          rw [hφ]
          exact hzp j u fun e => hu (e ▸ j.2)
        rw [map_pow, ha, show S.proj u (φ (.ofAdd c)) = 1 from DFunLike.congr_fun this _, one_pow]
        exact IsOfFinOrder.one
    have haU : a ^ k ∈ S.U := S.mem_U.2 (by rw [map_pow, hak])
    have hafin : IsOfFinOrder a := (h.indep _ haU hcomp).of_pow hk.ne'
    funext v
    obtain ⟨f, hf, hcf⟩ := exists_classHom_of_mem_homs h.hom'
    let π : S.H →* Multiplicative ℤ_[p] := f.comp (S.art.toMonoidHom.comp (S.part {v.1}).toMonoidHom)
    have h1 := toAdd_eq_zero_of_finOrder π hafin
    rw [ha, lin] at h1
    have h2 : ∀ u : ι, (π (z u)).toAdd = if u = v then 1 else 0 := by
      intro u
      show (f (S.art (S.part {v.1} (S.loc u.1.1.place (g u))))).toAdd = _
      rw [← hcf, comp_loc h.hom' _ (hgD u), hgξ, F.prime_place]
      by_cases e : u = v
      · subst e; simp
      · rw [if_neg e, if_neg fun e' => e (Subtype.ext (Subtype.ext e'.symm))]
    rw [Finset.sum_eq_single v (fun u _ hu => by simp [h2, hu]) (by simp)] at h1
    simpa [h2] using h1
  have hrange : Fintype.card ι ≤ Module.finrank ℤ_[p] (LinearMap.range Φ) := by
    let T : (ι → ℤ_[p]) →ₗ[ℤ_[p]] Module.Dual ℤ_[p] (LinearMap.range Φ) :=
      (LinearMap.range Φ).subtype.dualMap ∘ₗ (dotProductEquiv ℤ_[p] ι).toLinearMap
    have hT : Function.Injective T := (injective_iff_map_eq_zero _).2 fun c hc => key c fun θ => by
      have := LinearMap.congr_fun hc ⟨Φ θ, θ, rfl⟩
      simpa [T, dotProduct] using this
    have := LinearMap.finrank_le_finrank_of_injective hT
    simpa [Module.finrank_linearMap_self] using this
  have hker : ∀ i, (⟨η i, hη i⟩ : S.homs ℤ_[p]) ∈ LinearMap.ker Φ := fun i => LinearMap.mem_ker.2 <| funext fun v => by
    obtain ⟨f, hf⟩ := S.mem_homs_iff.1 (hη i)
    show η i (g v) = 0
    rw [← hk i _ (hz v), hzS, hf, hf, Lev.toCl_out]
  have hi : LinearIndependent ℤ_[p] fun i => (⟨⟨η i, hη i⟩, hker i⟩ : LinearMap.ker Φ) :=
    LinearIndependent.of_comp ((S.homs ℤ_[p]).subtype ∘ₗ (LinearMap.ker Φ).subtype) hind
  have h1 := hi.fintype_card_le_finrank
  rw [Fintype.card_fin] at h1
  have h2 := (LinearMap.ker Φ).finrank_quotient_add_finrank
  rw [Φ.quotKerEquivRange.finrank_eq, finrank_homs hfull] at h2
  have h3 : Fintype.card ι = {v ∈ S.primes | v.place.IsDeep F.G ∧ ¬ Van ψ v.place}.card := by
    rw [Fintype.card_subtype]
    refine Finset.card_bij (fun v _ => v.1) (fun v hv => ?_) (fun a _ b _ e => Subtype.ext e) fun v hv => ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      exact ⟨v.2, hv⟩
    · simp only [Finset.mem_filter] at hv
      exact ⟨⟨v, hv.1⟩, by simpa using hv.2, rfl⟩
  have h4 := Finset.card_filter_add_card_filter_not (s := S.primes.filter fun v => v.place.IsDeep F.G) (fun v => Van ψ v.place)
  rw [Finset.filter_filter, Finset.filter_filter] at h4
  have h5 : splitRank S ψ + Fintype.card ι = F.d + (S.primes.filter fun v => v.place.IsDeep F.G).card := by
    rw [h3, ← h4, ← add_assoc]; unfold splitRank; congr!
  omega

theorem coords_rank (h : IsTowerLayer S ψ ξ) {G₀ : Set S.LevelClassGroup} (hG : S.art '' torsionUniformiserSubgroup S ψ ⊆ G₀) {r : ℕ}
    {π : Fin r → S.LevelClassGroup →* Multiplicative ℤ_[p]} {φ : Multiplicative (Fin r → ℤ_[p]) →ₜ* S.LevelClassGroup}
    (hπ : ∀ i v, (π i (φ v)).toAdd = v.toAdd i) (h1 : ∀ i, ∀ g ∈ G₀, π i g = 1) :
    r ≤ splitRank S ψ + 1 ∧ ∀ g₀ : F.G, S.toCl g₀ ∈ G₀ → ψ g₀ ≠ 0 → r ≤ splitRank S ψ := by
  classical
  let η : Fin r → F.G → ℤ_[p] := fun i x => (π i (S.toCl x)).toAdd
  have hη : ∀ i, η i ∈ S.homs ℤ_[p] := fun i => S.mem_homs_iff.2 ⟨π i, fun _ => rfl⟩
  let b : Fin r → F.G := fun j => S.out (φ (.ofAdd (Pi.single j 1)))
  have hb : ∀ i j, η i (b j) = (Pi.single j 1 : Fin r → ℤ_[p]) i := fun i j => by simp [η, b, hπ]
  have hk : ∀ i, ∀ a ∈ torsionUniformiserSubgroup S ψ, η i (S.out (S.art a)) = 0 := fun i a ha => by
    simp [η, h1 i _ (hG ⟨a, ha, rfl⟩)]
  have hind : LinearIndependent ℤ_[p] η := Fintype.linearIndependent_iff.2 fun c hc j => by
    simpa [hb, Pi.single_apply] using congrFun hc (b j)
  refine ⟨rank_le h η hη hind hk, fun g₀ hg hne => ?_⟩
  have hk' : ∀ a ∈ torsionUniformiserSubgroup S ψ, ψ (S.out (S.art a)) = 0 := fun a ha => by
    obtain ⟨f, hf, -⟩ := exists_classHom_of_mem_homs h.hom
    rw [hf, Lev.toCl_out, map_art_eq_one_of_comp_eq_zero h.hom hf (nul_subset_nrm h.hom ha), toAdd_one]
  have hind' : LinearIndependent ℤ_[p] (Fin.cons ψ η : Fin (r + 1) → F.G → ℤ_[p]) := by
    refine Fintype.linearIndependent_iff.2 fun c hc => ?_
    have h0 : c 0 = 0 := by
      have := congrFun hc g₀
      simpa [Fin.sum_univ_succ, η, h1 _ _ hg, hne] using this
    refine Fin.cases h0 fun j => ?_
    simpa [Fin.sum_univ_succ, h0, hb, Pi.single_apply] using congrFun hc (b j)
  have := rank_le h (Fin.cons ψ η) (Fin.cases h.hom hη) hind' (Fin.cases hk' hk)
  omega

theorem ker_mem (h : IsTowerLayer S ψ ξ) (l : IsLayer ψ n ψ') (hS' : (S.above l.le).HasSplitArtinAndInjectiveUnits) (K : Type) [Field K] [CharP K p]
    {B : Set (S.above l.le).H} (hB : (S.above l.le).mapH S l.le ⁻¹' torsionUniformiserSubgroup S ψ ⊆ B) (y : (S.above l.le).LevelClassGroup)
    (hy : Cl.map l.le (le_refl S.set) y = 1) :
    of K y - 1 ∈ (augIdeal K ((S.above l.le).art '' B)).radical := by
  obtain ⟨s, hs⟩ := hS'.split
  obtain ⟨x, rfl⟩ : ∃ x, (S.above l.le).art x = y := ⟨s y, hs y⟩
  have hU : (S.above l.le).mapH S l.le x ∈ S.U := S.mem_U.2 ((S.above l.le).art_mapH_eq_map_art S l.le rfl x |>.trans hy)
  obtain ⟨b, hb, e⟩ := IsTwin.exists_norm_pow h.toIsTwin l hS' hU
  refine ⟨p ^ n, ?_⟩
  rw [sub_pow_char_pow, one_pow, ← map_pow, ← map_pow]
  refine of_sub_one_mem_augIdeal ⟨x ^ p ^ n / b, hB ?_, ?_⟩
  · show (S.above l.le).mapH S l.le _ ∈ torsionUniformiserSubgroup S ψ
    rw [map_div, map_pow, e, div_self']
    exact fun v => .inl (by rw [map_one]; exact IsOfFinOrder.one)
  · rw [map_div, (S.above l.le).mem_U.1 hb, div_one]

theorem of_art_sub_one_mem_map_augIdeal (h : IsTowerLayer S ψ ξ) (l : IsLayer ψ n ψ') {K : Type} [Field K] [CharP K p]
    {B : Set (S.above l.le).H} (hB : (S.above l.le).mapH S l.le ⁻¹' torsionUniformiserSubgroup S ψ ⊆ B) {a : S.H} (ha : a ∈ torsionUniformiserSubgroup S ψ) :
    of K (S.art a) - 1 ∈ (augIdeal K ((S.above l.le).art '' B)).map (push K (Cl.map l.le (le_refl S.set))).toRingHom := by
  obtain ⟨x, rfl⟩ := IsTwin.nrm_le_range h.toIsTwin l (nul_subset_nrm h.hom ha)
  erw [map_push_augIdeal]
  exact of_sub_one_mem_augIdeal ⟨_, ⟨x, hB ha, rfl⟩, ((S.above l.le).art_mapH_eq_map_art S l.le rfl x).symm⟩

theorem fibre_cutsCl (h : IsTowerLayer S ψ ξ) (l : IsLayer ψ n ψ') (hS' : (S.above l.le).HasSplitArtinAndInjectiveUnits) (hw : w₀ ∈ S)
    (hv : ¬ Van ψ w₀) :
    ∃ R, CutsCl (S.above l.le) ((S.above l.le).mapH S l.le ⁻¹' torsionUniformiserSubgroup S ψ ∪ Set.range ((S.above l.le).loc w₀)) (splitRank S ψ) R := by
  classical
  set B := (S.above l.le).mapH S l.le ⁻¹' torsionUniformiserSubgroup S ψ ∪ Set.range ((S.above l.le).loc w₀) with hBdef
  obtain ⟨g₀, hgD, hgψ, -⟩ := h.onto w₀ hw hv 1 0
  let K := ZMod p
  obtain ⟨r, π, φ, hπ, h1, hk⟩ := exists_coords_mod (p := p) S.LevelClassGroup (S.art '' torsionUniformiserSubgroup S ψ ∪ {S.toCl (g₀ ^ p ^ n)})
  have hr : r ≤ splitRank S ψ := (coords_rank h Set.subset_union_left hπ h1).2 _ (.inr rfl) (by
    rw [homs_pow h.hom, hgψ, mul_one]
    exact Nat.cast_ne_zero.2 (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))
  have hc := cuts_of_linear (K := K) hπ hk (k := 0) (m := splitRank S ψ) Fin.elim0 (fun i => i.elim0) linearIndependent_empty_type hr
  obtain ⟨R, hc⟩ : ∃ R, Cuts (augIdeal K ((S.above l.le).art '' B)) (splitRank S ψ) R := by
    let ν : (S.above l.le).LevelClassGroup →ₜ* S.LevelClassGroup := Cl.map l.le (le_refl S.set)
    refine descend ν n (fun c => ?_) (ker_mem h l hS' K Set.subset_union_left) ?_ hc
    · obtain ⟨g, rfl⟩ : ∃ g, S.toCl g = c := ⟨S.out c, S.toCl_out c⟩
      exact ⟨_, (toCl_pow_mem h l g).2⟩
    · refine le_trans ?_ Ideal.le_radical
      rw [Ideal.span_eq_bot.2 (by simp), sup_bot_eq]
      refine augIdeal_le.2 ?_
      rintro _ (⟨a, ha, rfl⟩ | rfl)
      · exact of_art_sub_one_mem_map_augIdeal h l Set.subset_union_left ha
      · obtain ⟨hg, e⟩ := toCl_pow_mem h l g₀
        rw [map_pow, ← e]
        erw [map_push_augIdeal]
        refine of_sub_one_mem_augIdeal ⟨_, ⟨_, .inr ⟨(g₀ : 𝔾 p) ^ p ^ n, rfl⟩, ?_⟩, rfl⟩
        exact (S.above l.le).artin_loc hw ⟨_, hg⟩ (pow_mem hgD _)
  refine ⟨R, ?_⟩
  obtain ⟨b, hb, H⟩ := Cuts.isOpen (J := tors K (S.above l.le).LevelClassGroup ⊔ augIdeal K ((S.above l.le).art '' B)) (RingHom.id K)
    (hc.of_le (by rw [Ideal.map_sup, map_augIdeal]; exact le_sup_right))
  intro Ω _ _ _
  have := H Ω (ZMod.castHom dvd_rfl Ω) fun e => hb ((map_eq_zero _).1 e)
  rwa [Ideal.map_sup, tors, map_augIdeal, map_augIdeal] at this

theorem fibre_cutsLink (h : IsTowerLayer S ψ ξ) (h𝔭 : IsTowerLayerLink S ψ 𝔭) (l : IsLayer ψ n ψ') (hS' : (S.above l.le).HasSplitArtinAndInjectiveUnits) :
    ∃ a ∈ (S.above l.le).U, IsOfFinOrder ((S.above l.le).mapH S l.le a) ∧ ∃ m R, m + 1 = splitRank S ψ ∧
      CutsLink _ (𝔭.comap (norm S l.le)) a ((S.above l.le).mapH S l.le ⁻¹' torsionUniformiserSubgroup S ψ) m R := by
  classical
  have hfull := h.large.toFull
  have hS : S.HasSplitArtinAndInjectiveUnits := hypU_of_full hfull
  have := h𝔭.prime
  obtain ⟨-, -, hgal, hunr, hidx⟩ := l.spec h.hom (bar_ne_zero h)
  obtain ⟨s, hsU, hso, -, hsk, -, -⟩ := exists_root hfull
  have hsfin : IsOfFinOrder s := orderOf_pos_iff.1 (hso ▸ Nat.pos_of_ne_zero fun e => F.cast_q_ne_zero (by simp [e]))
  obtain ⟨x, hx⟩ := IsTwin.nrm_le_range h.toIsTwin l
    (nul_subset_nrm h.hom (show s ∈ torsionUniformiserSubgroup S ψ from fun v => .inl (MonoidHom.isOfFinOrder (S.proj v).toMonoidHom hsfin)))
  let ψn : F.G → ZMod (p ^ n) := fun g => PadicInt.toZModPow n (ψ g)
  have hψn : ψn ∈ S.homs (ZMod (p ^ n)) :=
    ⟨fun a b => by simp [ψn, h.hom.1], fun g hg => by simp [ψn, h.hom.2 g hg]⟩
  have hkn : ∀ g : F.G, (g : 𝔾 p) ∈ F'.G ↔ ψn g = 0 := fun g => by
    rw [l.mem_iff, ← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
  obtain ⟨a, haU, hax⟩ := exists_unit_norm l.le hS' hψn hkn (x := x) (hx ▸ hsU)
  rw [hx] at hax
  refine ⟨a, haU, hax ▸ hsfin, ?_⟩
  have hd : 1 ≤ splitRank S ψ := by have := (le_finrank_homs hfull).2; unfold splitRank; omega
  obtain ⟨m, hm⟩ : ∃ m, m + 1 = splitRank S ψ := ⟨_, Nat.sub_add_cancel hd⟩
  refine ⟨m, ?_⟩
  let K := 𝔭.ResidueField
  have : CharP K p := charP_at h𝔭.p_mem
  let y : Pt ℤ_[p] S.LevelClassGroup K := algebraMap S.Λ K
  have hy : ∀ {z}, y z = 0 ↔ z ∈ 𝔭 := Ideal.algebraMap_residueField_eq_zero
  let ν : (S.above l.le).LevelClassGroup →ₜ* S.LevelClassGroup := Cl.map l.le (le_refl S.set)
  let x₀ : Pt ℤ_[p] (S.above l.le).LevelClassGroup K := y.comp (norm S l.le)
  let Tζ := y.taylor S.zeta
  let Tζ' := y.taylor S.zeta'
  have htay : ∀ μ, push K ν (x₀.taylor μ) = y.taylor (norm S l.le μ) := fun μ =>
    (RingHom.congr_fun (Pt.taylor_pull (x := y) (φ := ν)) μ).symm
  obtain ⟨r, π, φ, hπ, h1, hk⟩ := exists_coords_mod (p := p) S.LevelClassGroup (S.art '' torsionUniformiserSubgroup S ψ)
  have hr := (coords_rank h subset_rfl hπ h1).1
  let η : Fin r → F.G → ℤ_[p] := fun i x => (π i (S.toCl x)).toAdd
  have hη : ∀ i, η i ∈ S.homs ℤ_[p] := fun i => S.mem_homs_iff.2 ⟨π i, fun _ => rfl⟩
  have hout : ∀ i, η i ∘ S.out = fun c => (π i c).toAdd := fun i => funext fun c => by simp [η]
  have l1 : ∀ j, lin (π j) Tζ = y (S.zetaMul (η j)) := fun j => by
    rw [S.apply_zetaMul (S.isFn_of_mem (hη j))]; simp only [Lev.int, hout]; rfl
  have l2 : ∀ j, lin (π j) Tζ' = y (S.zetaMul (F.dε * η j)) := fun j => by
    rw [S.apply_zetaMul ((S.isFn_dε).mul (S.isFn_of_mem (hη j))), Lev.int,
      show (F.dε * η j) ∘ S.out = (F.dε ∘ S.out) * (η j ∘ S.out) from rfl, hout]
    exact moment_moment_taylor₂ _ (S.isFn_dε).continuous (continuous_lin _) y
  have hind : LinearIndependent K fun (i : Fin 2) (j : Fin r) => lin (π j) (![Tζ, Tζ'] i) := by
    refine Fintype.linearIndependent_iff.2 fun c hc => ?_
    have hrow : ∀ j, c 0 * y (S.zetaMul (η j)) + c 1 * y (S.zetaMul (F.dε * η j)) = 0 := fun j => by
      rw [← l1, ← l2]; simpa [Fin.sum_univ_two] using congrFun hc j
    obtain ⟨⟨A0, d0⟩, hA⟩ := IsLocalization.surj (nonZeroDivisors (S.Λ ⧸ 𝔭)) (c 0)
    obtain ⟨⟨A1, d1⟩, hA1⟩ := IsLocalization.surj (nonZeroDivisors (S.Λ ⧸ 𝔭)) (c 1)
    obtain ⟨a0, ha0⟩ := Ideal.Quotient.mk_surjective (A0 * d1.1)
    obtain ⟨a1, ha1⟩ := Ideal.Quotient.mk_surjective (A1 * d0.1)
    have q0 : y a0 = c 0 * algebraMap _ K d0.1 * algebraMap _ K d1.1 := by
      rw [hA, ← map_mul, ← ha0]; rfl
    have q1 : y a1 = c 1 * algebraMap _ K d0.1 * algebraMap _ K d1.1 := by
      rw [mul_right_comm, hA1, ← map_mul, ← ha1]; rfl
    obtain ⟨k0, k1⟩ := h𝔭.rank a0 a1 0 (fun θ hθ => by
      obtain ⟨f, hf⟩ := S.mem_homs_iff.1 hθ.1
      have hf0 : ∀ g ∈ S.art '' torsionUniformiserSubgroup S ψ, f g = 1 := by
        rintro _ ⟨b, hb, rfl⟩
        refine map_art_eq_one_of_comp_eq_zero hθ.1 hf fun v => ?_
        obtain ⟨f', -, hc'⟩ := exists_classHom_of_mem_homs hθ.1
        rcases hb v with hfin | ⟨hdv, hnv, -⟩
        · rw [hc']; exact toAdd_eq_zero_of_finOrder (f'.comp S.art.toMonoidHom) (part_finOrder hfin)
        · have hvan := (hθ.2 _ (S.mem_primes.1 v.2)).resolve_left hnv
          exact comp_van hθ.1 hvan b
      let co : Fin r → ℤ_[p] := fun i => (f (φ (.ofAdd (Pi.single i 1)))).toAdd
      have hθe : θ = fun x => ∑ i, (π i (S.toCl x)).toAdd * co i := funext fun x =>
        (hf x).trans (expand hπ hk f hf0 (S.toCl x))
      have key : ∀ (u : Iwasawa K S.LevelClassGroup), measureIntegral u (θ ∘ S.out) = ∑ i, padicIntHom p K (co i) * lin (π i) u := by
        intro u
        rw [show θ ∘ S.out = ∑ i, co i • (fun c => (π i c).toAdd) from funext fun c => by
          simp [hθe, mul_comm]]
        have : ∀ t : Finset (Fin r), Continuous (∑ i ∈ t, co i • fun c => (π i c).toAdd) ∧
            measureIntegral u (∑ i ∈ t, co i • fun c => (π i c).toAdd) = ∑ i ∈ t, padicIntHom p K (co i) * lin (π i) u := fun t => by
          induction t using Finset.induction with
          | empty =>
            refine ⟨by rw [Finset.sum_empty]; exact continuous_const, ?_⟩
            have h0 := moment_smul_right u (continuous_lin (π := (1 : S.LevelClassGroup →* Multiplicative ℤ_[p]))) 0
            simpa using h0
          | insert i t hi ih =>
            have hcont : Continuous (co i • fun c => (π i c).toAdd) := (continuous_lin (π i)).const_smul _
            rw [Finset.sum_insert hi, Finset.sum_insert hi]
            exact ⟨hcont.add ih.1, by rw [moment_add_right u hcont ih.1, ih.2, moment_smul_right u (continuous_lin (π i))]; rfl⟩
        exact (this _).2
      have n1 : y (S.zetaMul θ) = ∑ i, padicIntHom p K (co i) * lin (π i) Tζ := by
        rw [S.apply_zetaMul (S.isFn_of_mem hθ.1)]; exact key Tζ
      have n2 : y (S.zetaMul (F.dε * θ)) = ∑ i, padicIntHom p K (co i) * lin (π i) Tζ' := by
        rw [S.apply_zetaMul ((S.isFn_dε).mul (S.isFn_of_mem hθ.1)), ← key]
        exact (moment_moment_taylor₂ _ (S.isFn_dε).continuous (S.isFn_of_mem hθ.1).continuous y).symm
      refine ⟨0, hy.1 ?_⟩
      simp only [Int.cast_zero, mul_zero, add_zero, map_add, map_mul, n1, n2, q0, q1, l1, l2, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ => ?_
      linear_combination (algebraMap _ K d0.1 * algebraMap _ K d1.1 * padicIntHom p K (co i)) * hrow i)
    have nd : ∀ d : nonZeroDivisors (S.Λ ⧸ 𝔭), algebraMap (S.Λ ⧸ 𝔭) K d.1 ≠ 0 := fun d => (IsLocalization.map_units K d).ne_zero
    intro i
    fin_cases i
    · have := hy.2 k0; rw [q0] at this; simpa [nd] using this
    · have := hy.2 k1; rw [q1] at this; simpa [nd] using this
  have hc := cuts_of_linear (K := K) hπ hk (m := m) ![Tζ, Tζ'] (fun i => ?_) hind (by omega)
  swap
  · fin_cases i <;> simp [Tζ, Tζ', hy, h𝔭.zeta_mem, h𝔭.zeta'_mem]
  obtain ⟨R, hc⟩ : ∃ R, Cuts (augIdeal K ((S.above l.le).art '' ((S.above l.le).mapH S l.le ⁻¹' torsionUniformiserSubgroup S ψ)) ⊔
      Ideal.span {x₀.taylor (S.above l.le).zeta, x₀.taylor ((S.above l.le).zetaDifferential ((S.above l.le).kummerClass a))}) m R := by
    refine descend ν n (fun c => ?_) (fun z hz => Ideal.radical_mono le_sup_left (ker_mem h l hS' K subset_rfl z hz))
      (le_radical fun Q hQ hle => ?_) hc
    · obtain ⟨g, rfl⟩ : ∃ g, S.toCl g = c := ⟨S.out c, S.toCl_out c⟩
      exact ⟨_, (toCl_pow_mem h l g).2⟩
    rw [Ideal.map_sup] at hle
    have e1 : y.taylor (norm S l.le (S.above l.le).zeta) ∈ Q := htay _ ▸
      hle (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_insert _ _))))
    have e2 : y.taylor (norm S l.le ((S.above l.le).zetaDifferential ((S.above l.le).kummerClass a))) ∈ Q := htay _ ▸
      hle (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))))
    have hpQ : ((p : ℕ) : Iwasawa K S.LevelClassGroup) ∈ Q := by rw [CharP.cast_eq_zero]; exact Q.zero_mem
    have e3 : Tζ ∈ Q := by
      obtain ⟨u, v, hu⟩ := kida l.le hgal hunr
      have : y.taylor (norm S l.le (S.above l.le).zeta) = y.taylor u * Tζ ^ F'.G.relIndex F.G := by
        rw [← sub_eq_zero, ← map_pow, ← map_mul, ← map_sub, hu, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul]
      rw [this] at e1
      refine hQ.mem_of_pow_mem _ ((hQ.mem_or_mem e1).resolve_left fun hu' => hQ.ne_top ?_)
      exact Q.eq_top_of_isUnit_mem hu' (u.isUnit.map y.taylor)
    have e4 : Tζ' ∈ Q := by
      have : Nontrivial (Iwasawa K S.LevelClassGroup ⧸ Q) := Ideal.Quotient.nontrivial_iff.2 hQ.ne_top
      have : IsLocalRing (Iwasawa K S.LevelClassGroup ⧸ Q) := IsLocalRing.of_surjective' (Ideal.Quotient.mk Q) Ideal.Quotient.mk_surjective
      have : CharP (Iwasawa K S.LevelClassGroup ⧸ Q) p := (CharP.charP_iff_prime_eq_zero Fact.out).2
        ((map_natCast (Ideal.Quotient.mk Q) p).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 hpQ))
      have : IsLocalHom (Ideal.Quotient.mk Q) := .of_surjective _ Ideal.Quotient.mk_surjective
      let xQ : Pt ℤ_[p] S.LevelClassGroup (Iwasawa K S.LevelClassGroup ⧸ Q) := (Ideal.Quotient.mk Q).comp y.taylor
      have hcent : xQ.centre = 𝔭 := by
        ext z
        show (Ideal.Quotient.mk Q (y.taylor z)) ∈ maximalIdeal _ ↔ _
        rw [mem_maximalIdeal, mem_nonunits_iff, isUnit_map_iff, Iwasawa.isUnit_iff, Pt.aug_taylor, isUnit_iff_ne_zero, not_not, hy]
      obtain ⟨u, hu⟩ := exists_projection l.le hS hS' xQ (Ideal.Quotient.eq_zero_iff_mem.2 e3)
        (by rw [hcent]; exact isSimple_of_isLink h𝔭.toIsLink)
        (by rw [hcent]; exact (l.isSimple h.hom h𝔭.toIsZero h𝔭.transverse).1)
      have hu := hu a haU
      rw [hax, hsk] at hu
      have h0 : xQ (norm S l.le ((S.above l.le).zetaDifferential ((S.above l.le).kummerClass a))) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 e2
      rw [h0] at hu
      have h3 : S.zetaDifferential F.σ ∈ Q.comap y.taylor := Ideal.mem_comap.2 (Ideal.Quotient.eq_zero_iff_mem.1 (show Ideal.Quotient.mk Q (y.taylor (S.zetaDifferential F.σ)) = 0 from (Units.mul_right_eq_zero u).1 hu.symm))
      have hp' : (p : S.Λ) ∈ Q.comap y.taylor := by simpa [Ideal.mem_comap] using hpQ
      exact (dzeta_σ_mem hp').1 h3
    refine sup_le (augIdeal_le.2 ?_) (Ideal.span_le.2 ?_)
    · rintro _ ⟨b, hb, rfl⟩
      exact hle (Ideal.mem_sup_left (of_art_sub_one_mem_map_augIdeal h l subset_rfl hb))
    · rintro _ ⟨i, rfl⟩
      fin_cases i
      exacts [e3, e4]
  refine ⟨R, hm, ?_⟩
  let T' := (Pt.univ ℤ_[p] (S.above l.le).LevelClassGroup).taylor
  obtain ⟨b, hb, H⟩ := Cuts.isOpen (J := tors (S.above l.le).Λ (S.above l.le).LevelClassGroup ⊔
      augIdeal (S.above l.le).Λ ((S.above l.le).art '' ((S.above l.le).mapH S l.le ⁻¹' torsionUniformiserSubgroup S ψ)) ⊔
      Ideal.span {T' (S.above l.le).zeta, T' ((S.above l.le).zetaDifferential ((S.above l.le).kummerClass a))}) x₀ (hc.of_le (by
    rw [Ideal.map_sup, Ideal.map_sup, map_augIdeal, Ideal.map_span, Set.image_pair, ← Pt.taylor_apply, ← Pt.taylor_apply]
    exact sup_le_sup_right le_sup_right _))
  intro Ω _ _ _ x hx
  have := H Ω x fun e => hb (hy.2 (show norm S l.le b ∈ 𝔭 by rw [← RingHom.mem_ker, hx] at e; exact e))
  rwa [Ideal.map_sup, Ideal.map_sup, tors, map_augIdeal, map_augIdeal, Ideal.map_span, Set.image_pair, ← Pt.taylor_apply,
    ← Pt.taylor_apply] at this

end ArtinAllFieldsProofs.LinearFormCutsDescent
