import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.GaloisCentralCharacter
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.CohomologyClasses
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.PartialLFunctionProducts
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.ArtinMap
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.Existence
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Values.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.LimitFields.AlgebraicCharacters
noncomputable section
open Matrix Filter Topology NumberField IsDedekindDomain
namespace ArtinSoluble.L.Op
open ArtinGalois.Z (FiniteAdeles₈ FiniteAdelicGeneralLinear₂ iK cpt finitePlaceInclusion₂ Under auxiliaryObject₂)
open Z.K (cob)
open C.Rec (Pole M)
open Loc
open Fam (Source Coef)
variable {p : ℕ} [Fact p.Prime] {B : Base p} {𝔰 : Source B} {K : IntermediateField ℚ Qb} [NumberField K] {f : Z.Form} {W : Basic}

theorem eulerAt_eq (h : f.G = K.fixingSubgroup) {v w} (u : Under K v w) : eulerAt K f w = f.euler (f.pl v) := by
  obtain ⟨v', a, e⟩ := Classical.epsilon_spec (p := fun H => ∃ v, Under K v w ∧ H = f.euler (f.pl v)) ⟨_, v, u, rfl⟩
  obtain ⟨g, m, k⟩ := CentralCharacterReciprocity.exists_smul a u
  exact e.trans (congrArg f.euler ((C.Zeta.place_eq_iff_exists_smul (F := f.K)).2 ⟨g, h.ge m, k⟩))

variable (𝔰) in
theorem source_j (x) : 𝔰.Q.j (Qb.toC x) = B.j x := UniformSpace.Completion.coe_injective _ ((RingHom.congr_fun 𝔰.ι_eq (Qb.toC x)).trans (B.coe_j x).symm)

theorem mem_tame {v w} (u : Under K v w) : w ∈ tame p K ↔ v.char ≠ p := CentralCharacterReciprocity.mem_tame u

theorem finite_pls_of_isFinitePlaceSet {T} (h : Z.IsFinitePlaceSet K.fixingSubgroup T) : (auxiliaryObject₂ K T).Finite := CentralCharacterReciprocity.placeSet_eq_image_place (K := K) T ▸ C.Zeta.ArtinReciprocity.finite_place_image_of_finite_char K h.2

theorem above_pls_inter_tame {T} (h : Fam.IsLev p K.fixingSubgroup T) : above p (auxiliaryObject₂ K T ∩ tame p K) = T := Set.ext fun v =>
  ⟨(·.elim (h.2 v) fun ⟨_, ⟨⟨_, m, a⟩, _⟩, b⟩ => let ⟨g, k, e⟩ := CentralCharacterReciprocity.exists_smul a b; e ▸ h.1.1 g k _ m),
    fun m => (em _).imp_right fun n => ⟨C.Zeta.pl K v, ⟨⟨v, m, rfl⟩, (mem_tame (CentralCharacterReciprocity.under_iff.2 rfl)).2 n⟩, rfl⟩⟩

theorem exists_aux {T} (h : Fam.IsLev p K.fixingSubgroup T) {q q' : QPlace} (hq : q.char ≠ p) (hq' : q' ∉ T) (ne : q.char ≠ q'.char) :
    ∃ A : Aux p K, above p A.S = T ∪ Z.primeOf K.fixingSubgroup q ∧ Under K q' A.q' := by
  have l : Fam.IsLev p K.fixingSubgroup (T ∪ Z.primeOf K.fixingSubgroup q) :=
    ⟨⟨fun g m v => Or.imp (h.1.1 g m v) fun ⟨a, k, e⟩ => ⟨g * a, mul_mem m k, by rw [mul_smul, e]⟩, (h.1.2.insert q.char).subset <| by
      rintro _ ⟨v, m | ⟨g, -, rfl⟩, rfl⟩; exacts [.inr ⟨v, m, rfl⟩, .inl (by simp [QPlace.char_smul])]⟩, fun v e => .inl (h.2 v e)⟩
  have u v : Under K v (C.Zeta.pl K v) := rfl
  refine ⟨⟨_, (finite_pls_of_isFinitePlaceSet l.1).inter_of_left _, Set.inter_subset_right, C.Zeta.pl K q', fun m => ?_,
    ⟨q'.char, _, dvd_rfl, fun d => hq' (h.2 _ ((Nat.prime_dvd_prime_iff_eq Fact.out q'.char_prime).1 d).symm)⟩, (CentralCharacterReciprocity.mem_char (u _) q'.char_prime).2 rfl,
    _, ⟨⟨q, .inr ⟨1, one_mem _, one_smul _ _⟩, u q⟩, (mem_tame (u q)).2 hq⟩, mt (CentralCharacterReciprocity.mem_char (u q) q'.char_prime).1 ne⟩, above_pls_inter_tame l, u _⟩
  obtain k | ⟨g, -, rfl⟩ := (above_pls_inter_tame l).le (.inr ⟨_, m, u q'⟩)
  exacts [hq' k, ne (by simp [QPlace.char_smul])]

theorem hasWts_of_isBasic (hW : 0 < W.κ) (hf : Fam.IsBasic B W f) (hG : f.G = K.fixingSubgroup) : ArtinGalois.Z.HasWeights₂ f K fun _ => (𝔰.𝒱 W).wt := 
  ⟨hG, hf.rank, fun g => by
    rw [hf.wt, show (𝔰.𝒱 W).wt = W.wt ∘ Fin.rev from funext (𝔰.basic W hW), ← Finset.image_image, Finset.image_univ_of_surjective Fin.rev_surjective]; rfl⟩

theorem val_eq_normalizedLValue_of_critical {s} (le : f.G ≤ B.F₀.fixingSubgroup) (h : f.Critical (Fam.type B s)) (T) :
    Val B.ι (𝔰.𝔭.Ω s) f {g | ∀ w ∈ f.wt g, 1 ≤ w} T = Fam.NormalizedLValue B (𝔰.per s) f T := by
  classical
  have : Finite (GQ ⧸ f.G) := Subgroup.quotient_finite_of_isOpen _ f.K.fixingSubgroup_isOpen
  have := Fintype.ofFinite (GQ ⧸ f.G)
  have e g : (∀ w ∈ f.wt g, 1 ≤ w) ↔ g ∈ Fam.type B s := ⟨fun k => (Finset.card_pos.1 (f.odd.pos.trans_eq (Z.PartialLFunctionIdentity.card_wt f g).symm)).elim fun w m => (h g w m).1 (k w m), fun k w m => (h g w m).2 k⟩
  have c := (Fam.Aut.isType (t := s) le).1
  have w (σ : GQ ⧸ f.G) : f.wt (Qb.conj • σ).out = f.wt (Qb.conj * σ.out) := by rw [← MulAction.Quotient.mk_smul_out, Z.PartialLFunctionIdentity.wt_out]; rfl
  obtain ⟨U, hU⟩ : ∃ U : Finset (GQ ⧸ f.G), ∀ σ, σ.out ∈ Fam.type B s ↔ σ ∈ U := ⟨{σ : GQ ⧸ f.G | σ.out ∈ Fam.type B s}.toFinset, by simp⟩
  simp only [e, Set.setOf_mem_eq, Val, Z.Form.Val, Z.Form.Per, hU, finprod_mem_finset_eq_prod]
  rw [Fam.NormalizedLValue, finprod_eq_prod_of_fintype, ← U.prod_mul_prod_compl, ← Finset.prod_equiv (s := U) (t := Uᶜ) (MulAction.toPerm Qb.conj)
    (fun σ => by rw [Finset.mem_compl, ← hU, ← hU, c, ← e, ← e, ← w]; rfl) fun _ _ => rfl, ← mul_assoc, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine congrArg (· * _) (Finset.prod_congr rfl fun σ m => ?_)
  rw [← hU] at m
  rw [MulAction.toPerm_apply, w, mul_left_comm, ← Finset.prod_mul_distrib]
  refine congrArg₂ _ (Finset.prod_congr rfl fun k a => (if_pos ((h _ k a).2 m)).symm) (Finset.prod_congr rfl fun k a => ?_)
  rw [Source.per, if_neg (mt (h _ k a).1 ((c _).1 m)), map_neg, neg_div]
  obtain a | a := k.even_or_odd <;> simp [a.neg_zpow]

theorem central_at (hf : Fam.IsBasic B W f) (hG : f.G = K.fixingSubgroup) {ω} (h : Z.IsChar f.G .univ ω) {v w} (u : Under K v w) (hv : v.char ≠ p)
    (e : ∀ φ, Z.IsFrob f.G v φ → ω φ = -(f.H B.ι v).coeff f.N) {ϖ} (hϖ : RamanujanSelberg.Unif w ϖ) :
    ((idelic K ω * idelic K (ArtinGalois.Z.eps p) ^ W.N.choose 2) (idele w ϖ) : ℂ_[p]) = -(f.H B.ι v).coeff W.N / Ideal.absNorm w.asIdeal ^ W.N.choose 2 := by
  have := Fam.Hecke.totallyComplex B.toZ K (hG.ge.trans hf.le_E)
  obtain ⟨φ, fr⟩ := Z.PartialLFunctionIdentity.exists_frob f v
  rw [hG] at h e fr
  have a := (idelic_spec h).1.frob v w u (fun i g m => by
    obtain ⟨k, ψ, a, b⟩ := id fr
    refine mul_left_cancel₀ (a := ω φ) (left_ne_zero_of_mul_eq_one (b := ω φ⁻¹) (by rw [← h.mul _ k _ (inv_mem k), mul_inv_cancel, h.one])) ?_
    rw [← h.mul _ k _ g, e _ fr, e _ ⟨mul_mem k g, ψ, a, mul_assoc _ φ i ▸ mul_mem b m⟩, mul_one]) _ _ fr hϖ
  have b := (idelic_spec (K := K) (χ := ArtinGalois.Z.eps p) { CentralCharacterReciprocity.eps_char p K.fixingSubgroup with unr := by simp }).1.frob v w u ((CentralCharacterReciprocity.eps_char p _).unr v hv) _ _ fr hϖ
  simp [a, b, e _ fr, CentralCharacterReciprocity.eps_frob u hv fr, hf.rank, div_eq_mul_inv]

theorem isCentral_of_isCentralCharacter (hf : Fam.IsBasic B W f) (hG : f.G = K.fixingSubgroup) {ω} (h : Fam.IsCC B f ω) :
    IsCentral B.ι f (idelic K ω * idelic K (ArtinGalois.Z.eps p) ^ W.N.choose 2) := by
  have := Fam.Hecke.totallyComplex B.toZ K (hG.ge.trans hf.le_E)
  refine ⟨fun x => ?_, (CentralCharacterReciprocity.of_ae K (h.2.and ((eventually_ne_atTop p).comap _))).mono fun w ⟨v, u, e, n⟩ ϖ hϖ => ?_⟩
  · rw [ContinuousMonoidHom.mul_apply, ContinuousMonoidHom.pow_apply, (idelic_spec (hG ▸ h.1)).1.global,
      (idelic_spec (K := K) (χ := ArtinGalois.Z.eps p) { CentralCharacterReciprocity.eps_char p K.fixingSubgroup with unr := by simp }).1.global, one_pow, one_mul]
  · rw [central_at hf hG h.1 u n e hϖ, eulerAt_eq hG u, hf.rank, eigen, Odd.neg_one_pow (n := W.N) ⟨_, rfl⟩]; simp [Z.Form.H]

variable [Algebra B.F₀ K] [IsScalarTower B.F₀ K Qb] {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → PField p}
  [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {X : Frame 𝔰.Q K 𝒦} {g : P → GQ} {χ : GQ → ℂ_[p]} {k : GQ → ℤ} {s : Bool}

def Frame.Along (X : Frame 𝔰.Q K 𝒦) (g : P → GQ) : Prop := ∀ v (x : K), (X.π v (algebraMap K _ x) : PadicAlgCl p) = B.j (g v x)

variable (𝔰) in
theorem exists_along (side : ∀ v, g v ∈ B.F₀.fixingSubgroup) (grp : ∀ v s, Fam.decompositionEmbedding₂ B (g v) s ∈ K.fixingSubgroup ↔ s ∈ (𝒦 v).fixingSubgroup)
    (rep : ∀ x : GQ, ∃! v, ∃ s, ∃ h ∈ K.fixingSubgroup, x = toAbsoluteGalois p (B.dec₀ s) * g v * h) : ∃ X : Frame 𝔰.Q K 𝒦, X.Along g := by
  have J (g : GQ) s x : B.j (g (Fam.decompositionEmbedding₂ B g s x)) = _ := CentralCharacterReciprocity.j_dec B g s x
  let G v : K →+* 𝒦 v := (B.j.comp ((g v).toRingHom.comp K.val.toRingHom)).codRestrict _ fun x => ClassFieldTheory₃.mem_of_fix fun s h =>
    (J _ _ _).symm.trans (congrArg (B.j <| g v ·) ((grp v s).2 h x))
  have hG v (s : PadicAbsoluteGaloisGroup₂ p) (x : K) : (s.toAlgHom.comp (𝒦 v).val).toRingHom.comp (G v) x = B.j ((toAbsoluteGalois p (B.dec₀ s) * g v) x) :=
    (J _ _ _).symm.trans (by simp [Fam.decompositionEmbedding₂])
  refine (exists_frame (Q := 𝔰.Q) G (fun v x => ?_) ⟨fun ⟨v, σ⟩ ⟨u, τ⟩ e => ?_, fun σ => ?_⟩).imp fun X h v x => congrArg Subtype.val (h v x)
  · rw [𝔰.σ_eq, source_j]
    exact congrArg B.j ((congrArg (g v) (IsScalarTower.algebraMap_apply _ K Qb x).symm).trans (side v x))
  · obtain ⟨s, rfl⟩ := CentralCharacterReciprocity.exists_galois_extending_embedding σ
    obtain ⟨t, rfl⟩ := CentralCharacterReciprocity.exists_galois_extending_embedding τ
    have m : (toAbsoluteGalois p (B.dec₀ s) * g v)⁻¹ * (toAbsoluteGalois p (B.dec₀ t) * g u) ∈ K.fixingSubgroup := fun x => by
      rw [mul_smul, inv_smul_eq_iff]; exact B.j.injective ((hG u t x).symm.trans ((congrArg (· x) e).symm.trans (hG v s x)))
    obtain rfl : v = u := (rep (toAbsoluteGalois p (B.dec₀ t) * g u)).unique ⟨s, _, m, by group⟩ ⟨t, 1, one_mem _, by group⟩
    exact congrArg _ (AlgHom.ext fun x => (s.symm_apply_eq.1 ((grp v (s⁻¹ * t)).1 (by
      simpa only [Fam.decompositionEmbedding₂, map_mul, map_inv, _root_.mul_inv_rev, mul_assoc] using m) x)).symm)
  · obtain ⟨a, ha⟩ := CentralCharacterReciprocity.exists_aut K B.j σ (Subsingleton.elim ..)
    obtain ⟨v, ⟨s, h, m, rfl⟩, -⟩ := rep a
    exact ⟨⟨v, s.toAlgHom.comp (𝒦 v).val⟩, RingHom.ext fun x => (hG v s x).trans (by rw [ha, AlgEquiv.mul_apply _ h, show h x = x from m x])⟩

theorem Frame.Along.idelic_inc (hX : X.Along g) {A : Type} [CommMonoid A] [TopologicalSpace A] [T2Space A] {χ : GQ → A}
    (h : Z.IsChar K.fixingSubgroup .univ χ) (v u) : (idelic K χ (X.inc v u) : A) = χ (Fam.decompositionEmbedding₂ B (g v) (art (𝒦 v) u)) := by
  have := X.totallyComplex
  rw [X.inc_eq]
  exact (idelic_spec h).1.loc p B (g v) _ _ _ (X.homeo v) (fun x => by rw [← hX, X.π_eq]; rfl) u

theorem Frame.Along.eps_inc (hX : X.Along g) (v u) : (idelic K (ArtinGalois.Z.eps p) (X.inc v u) : ℂ_[p]) =
    (∏ σ, embIn ℂ_[p] σ u.val) * (p : ℂ_[p]) ^ (-(Algebra.norm ℚ_[p] u.val).valuation) := by
  have e s : cyclotomicCharacter Qb p (Fam.decompositionEmbedding₂ B (g v) s).toRingEquiv = cyclotomicCharacter (PadicAlgCl p) p s.toRingEquiv := by
    rw [show Fam.decompositionEmbedding₂ B (g v) s = toAbsoluteGalois p (B.dec (ofAbsGaloisRat p (g v)) s) by simp [Fam.decompositionEmbedding₂, B.dec_apply]]; exact B.eps_dec
  rw [hX.idelic_inc (χ := ArtinGalois.Z.eps p) { CentralCharacterReciprocity.eps_char p K.fixingSubgroup with unr := by simp }, ArtinGalois.Z.eps, e, ClassFieldTheory₃.cyclotomic (mk_art_eq_artin _ u).symm, map_mul, map_zpow₀, map_natCast,
    IsScalarTower.algebraMap_apply ℚ_[p] (PadicAlgCl p), Algebra.norm_eq_prod_embeddings, map_prod]; rfl

theorem Frame.Along.wt_eq (hX : X.Along g) (h : Fam.HasWt B K.fixingSubgroup χ k) {v σ} {a : GQ} (e : ∀ x, X.emb ⟨v, σ⟩ x = Qb.toC (a x)) :
    wt ((idelic K χ).comp (X.inc v)) σ = k a ∧ B.side (ofAbsGaloisRat p a) = side σ := by
  constructor
  · obtain ⟨s, rfl⟩ := CentralCharacterReciprocity.exists_galois_extending_embedding σ
    have J s x : B.j (g v (B.toZ.loc (g v) s x)) = s (B.j (g v x)) := by rw [CentralCharacterReciprocity.loc_eq, CentralCharacterReciprocity.j_dec]
    have m (s : (𝒦 v).fixingSubgroup) : B.toZ.locHom (g v) s ∈ K.fixingSubgroup := fun (x : K) =>
      (g v).injective (B.j.injective ((J _ _).trans (by rw [← hX]; exact s.2 _)))
    let φ : (𝒦 v).fixingSubgroup →* ℂ_[p] := ⟨⟨fun s => χ (B.toZ.locHom (g v) s), (congrArg χ (map_one _)).trans h.isChar.one⟩,
      fun a b => (congrArg χ (map_mul _ a.1 b.1)).trans (h.isChar.mul _ (m a) _ (m b))⟩
    have c : Continuous φ := h.isChar.cont.comp_continuous ((map_continuous _).comp continuous_subtype_val) m
    refine .trans (wt_congr (.of_forall fun u => ?_) _) ((Fam.Hecke.wt_of_isAlg B.toZ h (g v)
      ⟨φ.toHomUnits, Units.continuous_iff.2 ⟨c, c.comp continuous_inv⟩⟩ one_pos (fun _ _ => rfl) s).trans (congrArg _ ?_))
    · rw [ClassFieldTheory₃.onUnits_eq _ (mk_art_eq_artin _ u).symm]
      exact Units.ext ((hX.idelic_inc h.isChar v u).trans (congrArg χ (CentralCharacterReciprocity.loc_eq ..).symm))
    rw [← mul_inv_cancel_left a (g v * _)]
    refine Fam.Aut.wt_mul h _ _ fun (x : K) => a.symm_apply_eq.2 (B.j.injective ((J s x).trans ?_))
    rw [← hX, ← source_j 𝔰, ← e, X.j_emb]; rfl
  let r : B.F₀ := ⟨B.root, IntermediateField.mem_adjoin_simple_self ℚ B.root⟩
  have := congrArg (· r) (X.emb_comp ⟨v, σ⟩)
  simp only [RingHom.comp_apply, e, show (algebraMap _ K r : Qb) = B.root from (IsScalarTower.algebraMap_apply _ K Qb r).symm] at this
  generalize side σ = t at this
  cases t <;> simp only [Quad.emb, ComplexEmbedding.conjugate_coe_eq, 𝔰.σ_eq, ← Qb.toComplex_conj, r] at this <;>
    simp [Base.side, B.mem_E₀, Qb.toC.injective this, B.conj_root_ne]

end ArtinSoluble.L.Op
