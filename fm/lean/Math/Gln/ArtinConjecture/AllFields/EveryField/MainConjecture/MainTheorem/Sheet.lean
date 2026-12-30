import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.MainTheorem.Fraction
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Sheet
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Correspondence
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.BaseCase
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Unobstructedness
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC.Mn
open ArtinSoluble hiding eps
open ArtinSoluble.CA IsLocalRing RankInduction₂ Function
open Gal (frob wildLev Wild GPt Mat toMat)
open RingHom (ker mem_ker)
open Pat (OO)
variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {W Λ R : Type} [CommRing W] [IsScal p W] [CommRing Λ] [CommRing R] {S : F.Lev} {D : Setting p} {A : D.Cls}

theorem seed_map {P : GPt F n R} {Q : GPt F n Λ} {f : R →+* Λ} {𝔰 : Ideal Λ} [𝔰.IsPrime] (h : Sh.IsSeedAt S P (𝔰.comap f))
    (t : Q.t = f ∘ P.t) (x : Q.x = fun g => (P.x g).map f) : Sh.IsSeedAt S Q 𝔰 := by
  obtain ⟨-, ht, ⟨c, hc, sp⟩, y, e, h⟩ := h
  let q := Ideal.quotientMap 𝔰 f le_rfl
  refine ⟨‹_›, t ▸ ht, ⟨f c, hc, fun m => ?_⟩, y.map q, fun g i => (congrArg q (e g i)).trans (by rw [GPt.χ, GPt.χ, x]; rfl), ?_⟩
  · let L : Mat n R →ₛₗ[f] Mat n Λ := ⟨⟨f.mapMatrix, map_add _⟩, fun _ _ => by ext; simp⟩
    refine Matrix.induction_on m (fun _ _ a b => by rw [smul_add]; exact add_mem a b) fun i k r => ?_
    rw [show f c • Matrix.single i k r = r • L (c • .single i k 1) by simp [L, mul_comm]]
    exact Submodule.smul_mem _ _ ((Submodule.span_le (p := .comap L (.span Λ (.range fun g => (Q.x g).y)))).2 (Set.range_subset_iff.2 fun g => Submodule.subset_span ⟨g, by rw [x]; rfl⟩) (sp (.single i k 1)))
  · rwa [show ker (y.map q) = ker y from RingHom.ker_comp_of_injective _ Ideal.quotientMap_injective]

theorem zero_ideal [Algebra W R] (P : Loc F n R) {Z} (𝔠 : RankInduction₂.Cond F) (l : Z ⊆ 𝔠.zero) : Cond.ideal W { zero := Z } P ≤ 𝔠.ideal W P := Ideal.span_mono fun r => by
  rintro (_ | ⟨v, g, i, k, o⟩ | ⟨v, g, i⟩ | ⟨v, g, j, t⟩ | ⟨v, g, i, h, e⟩ | ⟨j, m⟩ | ⟨_, _, _, _, _, ⟨⟩, _⟩ | ⟨_, _, _, _, ⟨⟩⟩ | ⟨_, _, _, _, ⟨⟩⟩ | ⟨_, ⟨⟩⟩)
  exacts [.w, .tri v g i k o, .chr v g i, .tors v g j t, (nomatch e), .zero j (l m)]

theorem exists_faces {𝔶 : Ideal (𝒰 W D.K n)} (y : RankInduction₂.IsBase A 𝔶) : ∀ᶠ S in high A, IsUnobstructed₃ 𝔶 S ∧ Cond.At {} 𝔶 ∧ S.Large ∧ ∃ (𝔰 : _) (𝔮 : Set ℕ → Ideal _),
    Sh.IsSeedAt S ⟨(uS W D.K n).t, (uS W D.K n).x, 0, 0⟩ 𝔰 ∧ RegAt (Cond.locus {} 𝔶 S) 𝔰 ∧ Monotone 𝔮 ∧
    ∀ Z, (𝔮 Z).IsPrime ∧ Cond.locus {} 𝔶 S ≤ 𝔮 Z ∧ 𝔮 Z ≤ 𝔰 ∧ (p : 𝒰 W D.K n) ∉ 𝔮 Z ∧ ∀ j, (uS W D.K n).t j ∈ 𝔮 Z ↔ j.1 ∈ Z := by
  filter_upwards [y.isSeedAt (n + 1), high_le y.eventually_isUnobstructed, high_le far_isLevel, Filter.mem_inf_of_right (Filter.mem_principal_self _)] with S sd U lev lg
  replace U : IsUnobstructed₃ 𝔶 S := U
  have a Z : Cond.At { zero := Z } 𝔶 := U.at_of_std (b := n + 1) ⟨fun v i l => (if_neg fun h => by have := h.2.1; omega).symm, nofun⟩
  have b : Cond.At (.diag { blk D (n + 1) with zero := .univ, modp := True }) 𝔶 := U.at_of_std (b := n + 1) ⟨fun _ _ _ => rfl, nofun⟩
  have le Z := locus_mono (zero_ideal _ _ (by exact Set.subset_univ Z)) le_rfl U U (a Z).1 b
  have mono : Monotone fun Z => Cond.locus { zero := Z } 𝔶 S := fun Z Z' l => locus_mono (zero_ideal _ _ l) le_rfl U U (a Z).1 (a Z')
  exact ⟨U, a ∅, lg, _, _, Filter.eventually_principal.1 sd S ⟨le_rfl, lg, ⟨S, lev.1⟩, rfl⟩ 0 0, U.regAt (a ∅) { U.nice b with ge := le ∅ }, mono,
    fun Z => ⟨(U.nice (a Z)).prime, mono Z.empty_subset, le Z, (U.p_mem (a Z)).1, U.t_mem (a Z)⟩⟩

theorem exists_point_isRep_residually_trivial [IsCNL R] [Algebra ℤ_[p] R] [Algebra W R] [IsLocalHom (algebraMap W R)] (f : 𝒰 W F n →ₐ[W] R) [IsLocalHom f] (le : Cond.all W n {} S ≤ ker f) :
    ∃ P : GPt F n R, P.t = f ∘ (uS W F n).t ∧ P.x = ((uS W F n).map f).x ∧ Sh.IsRep S P ∧ (pointData P).hom W = f.comp (data W F n) ∧
      (∀ v ∉ S.primes, P.η v = 0) ∧ ∀ i g, P.χ i g - 1 ∈ maximalIdeal R := by
  obtain ⟨P, t, x, r, d, z⟩ := Sh.SolutionCorrespondence.exists_rep f le
  have := RankInduction₂.Rep.local_comp f (data W F n)
  refine ⟨P, t, x, r, .trans (congrArg (Dat.hom W) (Dat.ext ?_ (funext₃ d.δ) (funext d.η) (funext₂ d.a))).symm (Dat.hom_map (f.comp (data W F n))), z, fun i g => ?_⟩
  · exact (congrArg (f ·.w) (map_data (O := W) (F := F) (n := n))).trans (le (Ideal.mem_sup_right Cond.Eqn.w.mem))
  · have : f ((uS W F n).co (.x g (.y i i))) ∈ maximalIdeal R := fun u => RankInduction₂.Rep.universalSolution_coord_mem_maximalIdeal _ (u.of_map f _)
    simpa [GPt.χ, x, Sol.co, ElementCoordinate.val] using this

variable [Algebra ℤ_[p] W]

structure IsSheet [IsCNL Λ] [Algebra ℤ_[p] Λ] [Algebra (OO W) Λ] (𝔣 : Frame W n S) (𝔫 : Sh.Num F) (P : GPt F n Λ) (𝔰 : Ideal Λ) (θ : 𝔣.Ops 𝔫 → Λ) : Prop where
  sheet : OnSheet S P 𝔰
  simple : Simple 𝔣 𝔫 (ker ((pointData P).hom (OO W)))
  val : IsVal 𝔣 𝔫 ((pointData P).hom (OO W)).toRingHom ⊥ (.id Λ) θ
  faces : ∃ 𝔮 : Set ℕ → Ideal Λ, Monotone 𝔮 ∧ ∀ Z, 𝔮 Z ≤ 𝔰 ∧ (p : Λ) ∉ 𝔮 Z ∧ (𝔮 Z).IsPrime ∧ ∀ j, P.t j ∈ 𝔮 Z ↔ j.1 ∈ Z
  res : Res (algebraMap (OO W) Λ)
  one : ∀ i g, P.χ i g - 1 ∈ maximalIdeal Λ

theorem exists_sheet {𝔶 : Ideal (𝒰 (OO W) D.K n)} (y : RankInduction₂.IsBase A 𝔶) : ∀ᶠ S in high A, ∀ (𝔣 : Frame W n S) 𝔫, Simple 𝔣 𝔫 (hecke (Cond.locus {} 𝔶 S)) →
    ∃ (Λ : Type) (_ : CommRing Λ) (_ : IsCNL Λ) (_ : IsDomain Λ) (_ : PComplete p Λ) (_ : Algebra ℤ_[p] Λ) (_ : Algebra (OO W) Λ) (P : GPt D.K n Λ) (𝔰 θ' : _),
    IsSheet 𝔣 𝔫 P 𝔰 θ' ∧ ∀ (R : Type) [CommRing R] [IsLocalRing R] [IsDomain R] [Algebra (OO W) R] (s : 𝒰 (OO W) D.K n →ₐ[OO W] R) [IsLocalHom s] θ,
      IsVal 𝔣 𝔫 (data (OO W) D.K n).toRingHom (Cond.locus {} 𝔶 S) s.toRingHom θ → ∃ ρ : Λ →ₐ[OO W] R, IsLocalHom ρ ∧ ∀ T, Central 𝔫 T → ρ (θ' T) = θ T := by
  filter_upwards [exists_faces y] with S ⟨U, at_, lg, 𝔰, 𝔮, sd, reg, mono, fa⟩ 𝔣 𝔫 si
  obtain ⟨a, c, f⟩ := exists_frac (J := (Cond.locus {} 𝔶 S).comap (data (OO W) D.K n).toRingHom) si
  have pr := (U.nice at_).prime
  obtain ⟨Λ, _, _, _, _, _, _, π, θ', _, k, p0, res, H, si, v⟩ := f.exists_ring res_ser pr (U.isCompleteNoetherianLocal_locus at_)
  have := res.loc
  obtain ⟨P, t, x, rep, e, z, one⟩ := exists_point_isRep_residually_trivial π ((U.nice at_).ge.trans k.ge)
  have ps := sd.prime
  obtain ⟨κ, _, g, rfl, -⟩ := exists_field 𝔰
  obtain ⟨θ₀, v₀⟩ := f.simple.exists_val pr reg
  obtain ⟨L, mL, hL⟩ := H.primes (y := θ₀) g fun T t => by rw [show ker π.toRingHom = _ from k]; exact f.takes v₀ T t
  obtain ⟨_, c𝔰⟩ := hL _ ps (k.le.trans reg.le) le_rfl
  have face Z : L (𝔮 Z) ≤ L (ker g) ∧ (p : Λ) ∉ L (𝔮 Z) ∧ (L (𝔮 Z)).IsPrime ∧ ∀ j, P.t j ∈ L (𝔮 Z) ↔ j.1 ∈ Z := by
    obtain ⟨a, b, c, d, e⟩ := fa Z
    obtain ⟨q, cm⟩ := hL _ a (k.le.trans b) c
    exact ⟨mL c, by rwa [← cm, Ideal.mem_comap, map_natCast] at d, q, fun j => by rw [t]; exact (Ideal.ext_iff.1 cm _).trans (e j)⟩
  rw [← c𝔰] at sd
  refine ⟨Λ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, P, L (ker g), θ',
    ⟨⟨D.f1, si.deep, lg, rep, seed_map (f := π.toRingHom) sd t x, p0, fun j => ?_, z⟩, by rw [e]; exact si, by rw [e]; exact v,
      ⟨_, mL.comp mono, face⟩, res, one⟩, fun R _ _ _ _ s _ θ v => ?_⟩
  · obtain ⟨a, -, b, c⟩ := face {j.1}ᶜ
    exact ⟨_, a, b, fun i => (c i).trans Fin.val_ne_iff⟩
  · obtain ⟨ρ, a, -, b⟩ := H.liftAlg s (Cond.locus {} 𝔶 S) (.id _) k.symm s.toRingHom v.1 (fun _ => rfl) (f.takes v)
    exact ⟨ρ, a, b⟩

end ArtinAllFields.EF.MC.Mn
