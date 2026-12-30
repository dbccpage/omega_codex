import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.ArtinMapLemmas
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.StandardTestsDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.LimitFields.LimitForms
noncomputable section
open Matrix Filter Topology NumberField IsDedekindDomain
namespace ArtinSoluble.L.Op
open Z.K (cob)
open ArtinGalois.Z (FiniteAdeles₈ FiniteAdelicGeneralLinear₂ iK cpt finitePlaceInclusion₂)
open ArtinGalois.Z (Under auxiliaryObject₂)
variable {K : IntermediateField ℚ Qb} [NumberField K] {A : Type} [CommMonoid A] [TopologicalSpace A] [T2Space A] {χ : GQ → A}

structure IsIdelic (χ : GQ → A) (χ' : (FiniteAdeles₈ K)ˣ →ₜ* Aˣ) : Prop where
  global : ∀ x : Kˣ, χ' (x.map (algebraMap K (FiniteAdeles₈ K)).toMonoidHom) = 1
  unr : ∀ S, Z.IsChar K.fixingSubgroup S χ → ∀ y : (FiniteAdeles₈ K)ˣ, (∀ w, ‖y.val w‖ = 1) → (∀ w ∈ auxiliaryObject₂ K S, y.val w = 1) → χ' y = 1
  frob : ∀ v w, Under K v w → (∀ i ∈ K.fixingSubgroup, i ∈ v.I → χ i = 1) → ∀ φ ϖ, Z.IsFrob K.fixingSubgroup v φ → RamanujanSelberg.Unif w ϖ →
    (χ' (idele w ϖ) : A) = χ φ
  loc : ∀ (p : ℕ) [Fact p.Prime] (B : Base p) (g : GQ) (𝒦 : PField p) (w : RamanujanSelberg.Pl K) (e : w.adicCompletion K ≃+* 𝒦), IsHomeomorph e →
    (∀ x : K, (e (algebraMap K _ x) : PadicAlgCl p) = B.j (g x)) →
    ∀ u : 𝒦ˣ, (χ' (idele w (u.map e.symm.toMonoidHom)) : A) = χ (Fam.decompositionEmbedding₂ B g (art 𝒦 u))

variable (K)

def IsRecip (r : (FiniteAdeles₈ K)ˣ → K.fixingSubgroup) : Prop := ∀ (A : Type) [CommMonoid A] [TopologicalSpace A] [T2Space A] (χ : GQ → A),
  Z.IsChar K.fixingSubgroup .univ χ → ∃ χ', IsIdelic χ χ' ∧ ∀ y, (χ' y : A) = χ (r y)

theorem exists_recip [IsTotallyComplex K] : ∃ r, IsRecip K r := by
  obtain ⟨Φ, gl, lo⟩ := CentralCharacterReciprocity.exists_univ K
  refine ⟨fun y => Quotient.out (Φ y), fun A _ _ _ χ h => ?_⟩
  obtain ⟨F, hF⟩ := CentralCharacterReciprocity.exists_lift (G := K.fixingSubgroup) ⟨⟨(χ ·), h.one⟩, fun a b => h.mul _ a.2 _ b.2⟩ h.cont.restrict
  have L v (w : (C.Zeta.ArtinReciprocity.pt K v).W) : (F.comp Φ (idele (C.Zeta.pl K v) (WeilDeligneTheory.weilReciprocityMap _ w)) : A) = χ w.1 := (congrArg (F · |>.1) (lo v w)).trans (hF _)
  refine ⟨F.comp Φ, ⟨fun x => (congrArg F (gl x)).trans (map_one F), fun S hS y y1 y2 => CentralCharacterReciprocity.eq_one_of_loc _ fun w x e => ?_, fun v w u un φ ϖ fr hϖ => ?_,
    fun p _ B g 𝒦 w e c he u => ?_⟩, fun y => (congrArg (F · |>.1) (QuotientGroup.out_eq' (Φ y)).symm).trans (hF _)⟩
  · obtain ⟨v, rfl⟩ := C.Zeta.ArtinReciprocity.place_surjective₂ K w
    by_cases m : v ∈ S
    · obtain rfl : x = 1 := Units.ext (e.trans (y2 _ ⟨v, m, rfl⟩))
      exact ((F.comp Φ).toMonoidHom.comp (.mk' (idele (C.Zeta.pl K v)) AdelicRules.idele_mul)).map_one
    obtain ⟨a, rfl, g, i, -⟩ := CentralCharacterReciprocity.exists_W v x
    exact Units.ext ((L v a).trans (hS.unr v m _ g (i ((congrArg norm e).trans (y1 _)))))
  · obtain rfl := CentralCharacterReciprocity.under_iff.1 u
    obtain ⟨a, rfl, g, -, f⟩ := CentralCharacterReciprocity.exists_W v ϖ
    exact (L v a).trans (CentralCharacterReciprocity.frob_eq h un (f hϖ) fr)
  · obtain ⟨v, a, h, k⟩ := CentralCharacterReciprocity.exists_symbol B c he u
    rw [h]; exact (L v a).trans (congrArg χ (k.trans (CentralCharacterReciprocity.loc_eq ..)))

def recip : (FiniteAdeles₈ K)ˣ → K.fixingSubgroup := Classical.epsilon (IsRecip K)

def idelic (χ : GQ → A) : (FiniteAdeles₈ K)ˣ →ₜ* Aˣ := Classical.epsilon fun χ' => IsIdelic χ χ' ∧ ∀ y, (χ' y : A) = χ (recip K y)

variable {K}

theorem idelic_spec [IsTotallyComplex K] (h : Z.IsChar K.fixingSubgroup .univ χ) :
    IsIdelic χ (idelic K χ) ∧ ∀ y, (idelic K χ y : A) = χ (recip K y) :=
  Classical.epsilon_spec (Classical.epsilon_spec (exists_recip K) A χ h)

variable {p : ℕ} [Fact p.Prime] {S : Set (RamanujanSelberg.Pl K)}

theorem exists_ray (fin : S.Finite) (sub : S ⊆ tame p K) (ν : (FiniteAdeles₈ K)ˣ →ₜ* ℂ_[p]ˣ) : ∃ V : OpenSubgroup (FiniteAdeles₈ K)ˣ,
    ∀ χ : (FiniteAdeles₈ K)ˣ →ₜ* ℂ_[p]ˣ, (∀ y, ‖(χ y : ℂ_[p]) - ν y‖ < 1) → ∀ u ∈ V, χ (part S u) = 1 := by
  refine ⟨⟨⨅ (χ : (FiniteAdeles₈ K)ˣ →ₜ* ℂ_[p]ˣ) (_ : ∀ y, ‖(χ y : ℂ_[p]) - ν y‖ < 1), (χ.toMonoidHom.comp (part S)).ker, Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_⟩,
    fun χ a u h => Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 h χ) a⟩
  filter_upwards [CentralCharacterReciprocity.ray fin sub, ((Units.continuous_val.comp ((map_continuous ν).comp (AdelicRules.continuous_part S))).tendsto' 1 1 (by simp)).eventually
    (eventually_norm_sub_lt 1 one_pos)] with u a b
  refine Subgroup.mem_iInf.2 fun χ => Subgroup.mem_iInf.2 fun h => a χ ?_
  rw [← sub_add_sub_cancel _ (ν (part S u) : ℂ_[p])]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (h _) b)

theorem isTwist_idelic [IsTotallyComplex K] (fin : S.Finite) (sub : S ⊆ tame p K) {χ : GQ → ℂ_[p]} (h : Z.IsChar K.fixingSubgroup (above p S) χ) :
    IsTwist p S (toChar (idelic K χ)) := by
  have i := (idelic_spec (K := K) (χ := χ) { h with unr := by simp }).1
  obtain ⟨V, hV⟩ := exists_ray fin sub (idelic K χ)
  refine ⟨fun x => congrArg Units.val (i.global x), eventually_of_mem V.mem_nhds_one fun u hu y => ?_, fun y hy => congrArg Units.val (i.unr _ h _ (fun w => ?_) ?_)⟩
  · simp [hV (idelic K χ) (by simp) u hu]
  · refine (congrArg norm (CharacterCase.GlobalRankOne.localComponent_part (tame p K \ S) w y)).trans ?_
    split_ifs; exacts [hy w, norm_one]
  rintro w ⟨v, m, u⟩
  refine (CharacterCase.GlobalRankOne.localComponent_part (tame p K \ S) w y).trans (if_neg fun k => m.elim ((CentralCharacterReciprocity.mem_tame u).1 k.1) fun ⟨w', a, b⟩ => k.2 ?_)
  rwa [HeightOneSpectrum.ext (u.trans b.symm)]

end ArtinSoluble.L.Op
