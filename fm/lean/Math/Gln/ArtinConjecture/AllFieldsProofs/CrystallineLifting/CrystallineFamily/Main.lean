import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.CrystallineFamily.ProductOfComponents
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.CrystallineFamily.Dilation
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.CrystallineFamily.Subfamily
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.CrystallineFamily.ComponentDimension
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.CrystallineFamily.FrobeniusRoots
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Components.ComponentExists
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Components.Part01
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.FiniteAlgebraDilation
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal ArtinAllFieldsProofs.CrystallinePath IsLocalRing MvPowerSeries
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 200000
variable {p : ℕ} [Fact p.Prime]

theorem exists_comp_point (C : Const p) (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] (w₀ : ℕ) (V : PadicHodge.LRep p C.N)
    (hV : BaseRep C 𝒦 w₀ V) (E : PField p) [FiniteDimensional ℚ_[p] E] :
    ∃ E' ≥ E, FiniteDimensional ℚ_[p] E' ∧ ∃ (X : Dom E') (ρ : 𝒦.fixingSubgroup → Mat (2 * C.b) X) (x : X.Pt),
      IsComp 𝒦 (hodge C w₀) X ρ ∧ pt ρ x = (fun s => (V s.1).val) ∧ ∀ a, x.f a ∈ E' := by
  obtain ⟨⟨-, hmul, hcont⟩, -⟩ := hV.crys.1
  let W : 𝒦.fixingSubgroup → Mat (2 * C.b) (PadicAlgCl p) := fun s => (V s.1).val
  have hW : IsLiftQ W := ⟨fun a b => congrArg Units.val (hmul _ a.2 _ b.2), hcont.domRestrict,
    fun s i j => lt_of_le_of_lt (hV.one s.1 s.2 i j) DomainFamilyAlgebra.norm_p⟩
  obtain ⟨E₁, _, hE₁⟩ := ArtinAllFieldsProofs.CrystallinePath.comp_exists C w₀ 𝒦 V hV.crys hW
  obtain ⟨X₀, ρ₀, hX₀, hx₀⟩ := hE₁ (E ⊔ E₁) le_sup_right inferInstance
  obtain ⟨x₀, ex₀⟩ := hx₀ W hW ⟨1, isUnit_one, fun g => by rw [one_mul, mul_one]⟩
  obtain ⟨E₂, le₂, fd₂, hval⟩ := x₀.finite
  obtain ⟨X, ρ, hX, hx⟩ := hE₁ E₂ (le_sup_right.trans le₂) fd₂
  obtain ⟨x, ex⟩ := hx W hW ⟨1, isUnit_one, fun g => by rw [one_mul, mul_one]⟩
  refine ⟨E₂, le_sup_left.trans le₂, fd₂, X, ρ, x, hX, ex, fun a => ?_⟩
  refine mem_of_gen x ?_ le_rfl hX.gen a
  rintro c ⟨s, i, j, rfl⟩
  have e : x.f (ρ s i j) = x₀.f (ρ₀ s i j) := congrFun₂ (congrFun (ex.trans ex₀.symm) s) i j
  exact e ▸ hval _

theorem span_gen {E : PField p} {B : Dom E} {σ : Type} (φ : MvPowerSeries σ (IntegerSubring₂ E) →ₐ[IntegerSubring₂ E] B) (S : Finset B)
    (hS : letI := φ.toRingHom.toAlgebra; Submodule.span (MvPowerSeries σ (IntegerSubring₂ E)) (S : Set B) = ⊤) (G : Set B)
    (h0 : ∀ c, ∀ s ∈ S, φ c * s ∈ G) (hz : (0 : B) ∈ G) (hadd : ∀ a ∈ G, ∀ b ∈ G, a + b ∈ G) (a : B) : a ∈ G := by
  let alg : Algebra (MvPowerSeries σ (IntegerSubring₂ E)) B := φ.toRingHom.toAlgebra
  suffices ∀ c, φ c * a ∈ G by simpa using this 1
  have ha : a ∈ Submodule.span (MvPowerSeries σ (IntegerSubring₂ E)) (S : Set B) := hS ▸ Submodule.mem_top
  induction ha using Submodule.span_induction with
  | mem s hs => exact fun c => h0 c s hs
  | zero => exact fun c => by simpa using hz
  | add a b _ _ ha hb => exact fun c => by rw [mul_add]; exact hadd _ (ha c) _ (hb c)
  | smul r a _ ha =>
    intro c
    have e : φ c * (r • a) = φ (c * r) * a := by
      rw [map_mul, mul_assoc]
      rfl
    rw [e]
    exact ha _

set_option maxHeartbeats 1600000 in
theorem lemma7a_aux : ST.lemma7a (p := p) := by
  classical
  intro C 𝒦 _ h𝒦 w₀ V hV I _ E ϖ hE
  obtain ⟨_, -, -, hϖ⟩ := hE
  obtain ⟨E', le, _, X, ρX, x, hX, ex, xval⟩ := exists_comp_point C 𝒦 w₀ V hV E
  obtain ⟨P, k, ⟨Pm, Pd, Proots⟩, -⟩ := ArtinAllFieldsProofs.CrystallinePath.lemma4 C w₀ 𝒦 X ρX hX
  have ϖn : ‖((inc le ϖ : IntegerSubring₂ E') : PadicAlgCl p)‖ < 1 := hϖ.1
  let π : IntegerSubring₂ E' := inc le ϖ
  have πm : π ∈ maximalIdeal (IntegerSubring₂ E') := IntegerSubring₂.not_isUnit.2 ϖn
  obtain ⟨cp, hcp⟩ := hϖ.2.2
  have p0 : (p : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hpπ : (p : IntegerSubring₂ E') = π ^ 3 * inc le cp := by
    have := congrArg (inc le) hcp
    rwa [map_natCast, map_mul, map_pow] at this
  have π0 : π ≠ 0 := fun h => p0 (by simpa [h] using congrArg Subtype.val hpπ)
  have pdiv : ∀ c : IntegerSubring₂ E', (p : IntegerSubring₂ E') ∣ c → ∃ e ∈ maximalIdeal (IntegerSubring₂ E'), c = π * e := fun c ⟨q, hq⟩ =>
    ⟨π * (π * (inc le cp * q)), Ideal.mul_mem_right _ _ πm, by rw [hq, hpπ]; ring⟩
  let zK : Fin C.N → IntegerSubring₂ E' := fun l => (1 + (p : IntegerSubring₂ E')) ^ (2 ^ (l.val + 1) * (resDeg 𝒦 / 2))
  have hzK : ∀ l, (zK l : PadicAlgCl p) = basePointMarks C 𝒦 l := fun l => by simp [zK, basePointMarks, zs, pow_mul]
  have zKu : ∀ l, IsUnit (zK l) := fun l => (IsUnit.pow _ (IsLocalRing.isUnit_of_mem_nonunits_one_sub_self _ (by
    show ¬ IsUnit (1 - (1 + (p : IntegerSubring₂ E')))
    simpa using DomainFamilyAlgebra.p_nonunit E')))
  have zK0 : ∀ l, basePointMarks C 𝒦 l ≠ 0 := fun l h => (zKu l).ne_zero (Subtype.ext ((hzK l).trans h))
  have zKdiv : ∀ l, ∃ e ∈ maximalIdeal (IntegerSubring₂ E'), zK l - 1 = π * e := fun l =>
    pdiv _ (Dvd.dvd.trans ⟨1, by ring⟩ (sub_one_dvd_pow_sub_one (1 + (p : IntegerSubring₂ E')) _))
  choose ez ezm hez using zKdiv
  obtain ⟨ew, ewm, hew⟩ : ∃ e ∈ maximalIdeal (IntegerSubring₂ E'), (w₀ : IntegerSubring₂ E') = π * e :=
    pdiv _ (by exact_mod_cast Nat.cast_dvd_cast (dvd_trans (dvd_pow_self p two_ne_zero) hV.wt.2.2))
  let xI : X →+* IntegerSubring₂ E' := x.f.codRestrict _ fun a => ⟨xval a, x.le a⟩
  have hxI : ∀ a, (xI a : PadicAlgCl p) = x.f a := fun a => rfl
  have Vdiv : ∀ s i j, ∃ e ∈ maximalIdeal (IntegerSubring₂ E'), xI ((ρX s - 1) i j) = π * e := fun s i j => by
    refine pdiv _ (DomainFamilyAlgebra.dvd_iff.2 ?_)
    show ‖x.f ((ρX s - 1) i j)‖ ≤ ‖((p : IntegerSubring₂ E') : PadicAlgCl p)‖
    rw [← DomainFamilyAlgebra.map_sub_one x.f, show (ρX s).map x.f = (V s.1).val from congrFun ex s]
    simpa using hV.one s.1 s.2 i j
  choose eV eVm heV using Vdiv
  let ψ₀ := psiRoots C 𝒦 w₀ (basePointMarks C 𝒦)
  have hroots : P.map x.f = ∏ i : Fin C.N, (Polynomial.X - Polynomial.C ((p : PadicAlgCl p) ^ k * ψ₀ i)) := by
    obtain ⟨α, hα, e⟩ := Proots x
    rw [ex] at hα
    rw [e]
    refine prod_scale (inv_ne_zero (pow_ne_zero k p0)) _ _ ?_
    simpa [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero k p0)] using roots_unique hα hV.roots
  have ψmem : ∀ i, (p : PadicAlgCl p) ^ k * ψ₀ i ∈ E' := fun i => by
    have hz : ∀ l, basePointMarks C 𝒦 l ∈ E' := fun l => hzK l ▸ (zK l).2.1
    refine mul_mem (pow_mem (natCast_mem E' p) k) ?_
    simp only [ψ₀, psiRoots]
    split_ifs <;> exact mul_mem (zpow_mem (natCast_mem E' p) _) (hz _)
  have ψne : ∀ i, (p : PadicAlgCl p) ^ k * ψ₀ i ≠ 0 := fun i => by
    refine mul_ne_zero (pow_ne_zero k p0) ?_
    simp only [ψ₀, psiRoots]
    split_ifs <;> exact mul_ne_zero (zpow_ne_zero _ p0) (zK0 _)
  let vr : Fin C.N → IntegerSubring₂ E' := fun i => ⟨_, ψmem i, root_le x.f x.le Pm (by
    rw [Polynomial.IsRoot, hroots, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp))⟩
  obtain ⟨n, φ, φi, φf, φdim, φm⟩ := noether X (π := π) πm π0
  let _ : Algebra (MvPowerSeries (Fin n) (IntegerSubring₂ E')) X := φ.toRingHom.toAlgebra
  have : Module.Finite (MvPowerSeries (Fin n) (IntegerSubring₂ E')) X := φf
  obtain ⟨S, hS⟩ := Module.finite_def.1 (inferInstance : Module.Finite (MvPowerSeries (Fin n) (IntegerSubring₂ E')) X)
  have span : ∀ (G : Set X), (∀ c, ∀ s ∈ S, φ c * s ∈ G) → (0 : X) ∈ G → (∀ a ∈ G, ∀ b ∈ G, a + b ∈ G) → ∀ a, a ∈ G :=
    span_gen φ S hS
  obtain ⟨N, _, _, _, _, j, n₀, β, injN, hjC, hjX, hn₀, hβ, hnC, hnX, hjP, hgen⟩ :=
    product X hX.geo φ φi φf φm x I S span P Pm (fun i : Fin C.N => (p : PadicAlgCl p) ^ k * ψ₀ i) hroots
  let g : (I × S) ⊕ (I × Fin C.N) → N := fun q => Sum.elim (fun q => j q.1 q.2.1) (fun q => β q.1 q.2) q
  let v : (I × S) ⊕ (I × Fin C.N) → IntegerSubring₂ E' := fun q => Sum.elim (fun q => xI q.2.1) (fun q => vr q.2) q
  let s' : (I × S) ⊕ (I × Fin C.N) → IntegerSubring₂ E' := fun q => Sum.elim (fun _ => 1) (fun q => vr q.2) q
  let t : I × Fin n → IntegerSubring₂ E' := fun q => xI (φ (MvPowerSeries.X q.2))
  have tm : ∀ q, t q ∈ maximalIdeal (IntegerSubring₂ E') := fun q => IntegerSubring₂.not_isUnit.2 (pt_lt x (φm q.2))
  obtain ⟨Q, θ, b, Qp, θC, θX, θg, bC, bX, bθ, hdim⟩ := dilate injN (IntegerSubring₂ E').subtype Subtype.val_injective n₀ hnC t tm
    (fun q => hnX q) g v (fun q => by rcases q with q | q; exacts [hn₀ _ _, hβ _ _]) hgen (fun q => π * s' q)
    (fun q => mul_ne_zero π0 (by rcases q with q | q; exacts [one_ne_zero, fun h => ψne q.2 (congrArg Subtype.val h)])) πm π0
  let ι := (I × Fin n) ⊕ ((I × S) ⊕ (I × Fin C.N))
  have c1 : CA.IsCNL (MvPowerSeries ι (IntegerSubring₂ E')) := { isAdicComplete := CA.isAdicComplete_mvPowerSeries _ }
  have c2 : IsLocalRing (MvPowerSeries ι (IntegerSubring₂ E') ⧸ Q) := IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
  have c3 : CA.IsCNL (MvPowerSeries ι (IntegerSubring₂ E') ⧸ Q) := CA.isCNL_of_surjective_of_nontrivial (Ideal.Quotient.mk Q) Ideal.Quotient.mk_surjective
  have c4 : CharZero (MvPowerSeries ι (IntegerSubring₂ E') ⧸ Q) := b.charZero
  have hmk : IsLocalHom (Ideal.Quotient.mk Q) := IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  have c5 : IsLocalHom (algebraMap (IntegerSubring₂ E') (MvPowerSeries ι (IntegerSubring₂ E') ⧸ Q)) := ⟨fun a h => by
    have h' : IsUnit ((MvPowerSeries.C a : MvPowerSeries ι (IntegerSubring₂ E'))) := hmk.map_nonunit _ h
    simpa using h'.map constantCoeff⟩
  have c6 : Finite (ResidueField (MvPowerSeries ι (IntegerSubring₂ E') ⧸ Q)) := by
    have : IsLocalHom (constantCoeff (σ := ι) (R := IntegerSubring₂ E')) := ⟨fun _ => MvPowerSeries.isUnit_iff_constantCoeff.2⟩
    have : Finite (MvPowerSeries ι (IntegerSubring₂ E') ⧸ maximalIdeal (MvPowerSeries ι (IntegerSubring₂ E'))) :=
      Finite.of_injective _ (ResidueField.map (constantCoeff (σ := ι) (R := IntegerSubring₂ E'))).injective
    exact Finite.of_surjective _ (Ideal.Quotient.lift_surjective_of_surjective (maximalIdeal (MvPowerSeries ι (IntegerSubring₂ E'))) (f :=
      (residue (MvPowerSeries ι (IntegerSubring₂ E') ⧸ Q)).comp (Ideal.Quotient.mk Q))
      (fun a ha => (residue_eq_zero_iff _).2 fun hu => ha (hmk.map_nonunit _ hu))
      (residue_surjective.comp Ideal.Quotient.mk_surjective))
  let B : Dom E' := ⟨MvPowerSeries ι (IntegerSubring₂ E') ⧸ Q⟩
  let K : IntegerSubring₂ E' →+* B := algebraMap (IntegerSubring₂ E') B
  let Xv : ι → B := fun c => Ideal.Quotient.mk Q (MvPowerSeries.X c)
  let θB : N →+* B := θ
  have θC' : ∀ o, θB (algebraMap (MvPowerSeries (I × Fin n) (IntegerSubring₂ E')) N (MvPowerSeries.C o)) = K o := θC
  have θX' : ∀ q, θB (algebraMap (MvPowerSeries (I × Fin n) (IntegerSubring₂ E')) N (MvPowerSeries.X q)) = K (t q) + K π * Xv (Sum.inl q) :=
    fun q => (θX q).trans (by rw [map_add, map_mul]; rfl)
  have θg' : ∀ q, θB (g q) = K (v q) + K (π * s' q) * Xv (Sum.inr q) :=
    fun q => (θg q).trans (by rw [map_add, map_mul]; rfl)
  obtain ⟨b₀, hb₀⟩ := B.exists_pt b fun o => bC o
  have bval : ∀ a : B, ∃ r : IntegerSubring₂ E', b₀.f a = r := fun a => by
    obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨r, hr⟩ := expands_zero h
    refine ⟨r, ?_⟩
    have : (h - MvPowerSeries.C r) ∈ RingHom.ker (b.comp (Ideal.Quotient.mk Q)) :=
      (Ideal.span_le.2 (Set.range_subset_iff.2 fun c => by simp [RingHom.mem_ker, bX])) hr
    rw [RingHom.mem_ker, RingHom.comp_apply, map_sub, map_sub, sub_eq_zero, bC] at this
    rw [hb₀]; exact this
  have bθ' : ∀ a, b₀.f (θB a) = n₀ a := fun a => by rw [hb₀]; exact bθ a
  have bX' : ∀ c, b₀.f (Xv c) = 0 := fun c => by rw [hb₀]; exact bX c
  have K0 : K π ≠ 0 := fun h => π0 (Subtype.ext ((b₀.lin π).symm.trans (by rw [h, map_zero]; rfl)))
  have Km : ∀ {o}, o ∈ maximalIdeal (IntegerSubring₂ E') → K o ∈ maximalIdeal B := fun {o} ho hu =>
    ho (isUnit_of_map_unit (algebraMap (IntegerSubring₂ E') B) _ hu)
  have Kπm : K π ∈ maximalIdeal B := Km πm
  have H : ∀ a : N, ∃ o c, θB a = K o + K π * c := by
    intro a
    have ha : a ∈ Algebra.adjoin (MvPowerSeries (I × Fin n) (IntegerSubring₂ E')) (Set.range g) := hgen ▸ Algebra.mem_top
    induction ha using Algebra.adjoin_induction with
    | mem a ha =>
      obtain ⟨q, rfl⟩ := ha
      exact ⟨v q, K (s' q) * Xv (Sum.inr q), by rw [θg', map_mul, mul_assoc]⟩
    | algebraMap h =>
      obtain ⟨r, hr⟩ := expands tm h
      have : h - MvPowerSeries.C r ∈ (Ideal.span {K π}).comap (θB.comp (algebraMap (MvPowerSeries (I × Fin n) (IntegerSubring₂ E')) N)) :=
        (Ideal.span_le (I := (Ideal.span {K π}).comap (θB.comp (algebraMap (MvPowerSeries (I × Fin n) (IntegerSubring₂ E')) N)))).2
          (Set.range_subset_iff.2 fun q => Ideal.mem_span_singleton.2 ⟨Xv (Sum.inl q), by
            rw [RingHom.comp_apply, map_sub, map_sub, θX', θC']; ring⟩) hr
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 (Ideal.mem_comap.1 this)
      refine ⟨r, c, ?_⟩
      rw [RingHom.comp_apply, map_sub, map_sub, θC'] at hc
      rw [← hc]; ring
    | add a a' _ _ ha ha' =>
      obtain ⟨o, c, e⟩ := ha; obtain ⟨o', c', e'⟩ := ha'
      exact ⟨o + o', c + c', by rw [map_add, map_add, e, e']; ring⟩
    | mul a a' _ _ ha ha' =>
      obtain ⟨o, c, e⟩ := ha; obtain ⟨o', c', e'⟩ := ha'
      exact ⟨o * o', K o * c' + c * K o' + K π * c * c', by rw [map_mul, map_mul, e, e']; ring⟩
  let h (u : I) : X →+* B := θB.comp (j u)
  have hlin : ∀ u o, h u (algebraMap _ X o) = K o := fun u o => by rw [RingHom.comp_apply, hjC, θC']
  have hb : ∀ u a, b₀.f (h u a) = x.f a := fun u a => (bθ' _).trans (hn₀ u a)
  have hloc : ∀ u, IsLocalHom (h u) := fun u => ⟨fun a ha => by_contra fun na =>
    pt_unit b₀ (by rw [hb]; exact pt_lt x na) ha⟩
  have div : ∀ (a : N) (e : IntegerSubring₂ E'), e ∈ maximalIdeal (IntegerSubring₂ E') → n₀ a = ((π * e : IntegerSubring₂ E') : PadicAlgCl p) →
      ∃ d ∈ maximalIdeal B, θB a = K π * d := fun a e he hv => by
    obtain ⟨o, c, eq⟩ := H a
    obtain ⟨r, hr⟩ := bval c
    refine ⟨c + K (e - r), pt_unit b₀ ?_, ?_⟩
    · rw [map_add, b₀.lin, hr]
      simpa using IntegerSubring₂.not_isUnit.1 he
    · have : o + π * r = π * e := Subtype.ext (by
        rw [← hv, ← bθ', eq, map_add, map_mul, b₀.lin, b₀.lin, hr]; rfl)
      rw [eq, mul_add, ← map_mul, show π * (e - r) = o by rw [mul_sub, ← this]; ring]; ring
  have hρ : ∀ u s i l, ∃ d ∈ maximalIdeal B, ((ρX s).map (h u) - 1) i l = K π * d := fun u s i l => by
    rw [DomainFamilyAlgebra.map_sub_one]
    exact div _ (eV s i l) (eVm s i l) (by rw [hn₀, ← hxI, heV])
  choose dρ dρm hdρ using hρ
  let dz : I → Fin C.N → B := fun u l => K (ez l) + K (zK l) * Xv (Sum.inr (Sum.inr (u, idx l)))
  have Xm : ∀ c, Xv c ∈ maximalIdeal B := fun c => pt_unit b₀ (by rw [bX']; simp)
  have dzm : ∀ u l, dz u l ∈ maximalIdeal B := fun u l => add_mem (Km (ezm l)) (Ideal.mul_mem_left _ _ (Xm _))
  let zB : I → Fin C.N → B := fun u l => K (zK l) * (1 + K π * Xv (Sum.inr (Sum.inr (u, idx l))))
  have hdz : ∀ u l, zB u l - 1 = K π * dz u l := fun u l => by
    simp only [zB, dz]
    have : K (zK l) - 1 = K π * K (ez l) := by rw [← map_mul, ← hez, map_sub, map_one]
    linear_combination this
  let D : Set B := {d | K π * d = (w₀ : B) ∨ (∃ u l, K π * d = zB u l - 1) ∨
    (∃ u s i l, K π * d = ((ρX s).map (h u) - 1) i l)}
  have cancel : ∀ {a a' : B}, K π * a = K π * a' → a = a' := fun e => mul_left_cancel₀ K0 e
  have hD : ∀ d ∈ D, d ∈ maximalIdeal B := by
    rintro d (e | ⟨u, l, e⟩ | ⟨u, s, i, l, e⟩)
    · rw [cancel (e.trans (show (w₀ : B) = K π * K ew by rw [← map_mul, ← hew, map_natCast]))]; exact Km ewm
    · rw [cancel (e.trans (hdz u l))]; exact dzm u l
    · rw [cancel (e.trans (hdρ u s i l))]; exact dρm u s i l
  let J := (Ideal.span (insert (K π) D)).radical
  have πJ : K π ∈ J := Ideal.le_radical (Ideal.subset_span (Set.mem_insert _ _))
  have DJ : ∀ {d}, d ∈ D → d ∈ J := fun hd => Ideal.le_radical (Ideal.subset_span (Set.mem_insert_of_mem _ hd))
  have Jm : J ≤ maximalIdeal B := (Ideal.IsPrime.radical_le_iff (maximalIdeal.isMaximal B).isPrime).2
    (Ideal.span_le.2 (Set.insert_subset_iff.2 ⟨Kπm, hD⟩))
  have Krad : ∀ {o}, o ∈ maximalIdeal (IntegerSubring₂ E') → K o ∈ (Ideal.span {K π}).radical := fun {o} ho => by
    obtain ⟨m, hm⟩ := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (IntegerSubring₂.not_isUnit.1 ho)).norm.eventually_lt_const
      (show ‖(0 : PadicAlgCl p)‖ < ‖(π : PadicAlgCl p)‖ by simpa using norm_pos_iff.2 fun h => π0 (Subtype.ext h)) |>.exists
    refine ⟨m, Ideal.mem_span_singleton.2 ?_⟩
    rw [← map_pow]
    exact map_dvd K (DomainFamilyAlgebra.dvd_iff.2 (by simpa using hm.le))
  have KJ : ∀ {o}, o ∈ maximalIdeal (IntegerSubring₂ E') → K o ∈ J := fun ho =>
    (Ideal.radical_mono (Ideal.span_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _)))) (Krad ho)
  let Good : B → Prop := fun a => ∃ o : IntegerSubring₂ E', a - K o ∈ Ideal.span {K π} * J
  have gadd : ∀ a a', Good a → Good a' → Good (a + a') := fun a a' ha ha' => by
    obtain ⟨o, ho⟩ := ha; obtain ⟨o', ho'⟩ := ha'
    refine ⟨o + o', ?_⟩
    rw [map_add, show a + a' - (K o + K o') = (a - K o) + (a' - K o') by ring]
    exact add_mem ho ho'
  have gmul : ∀ a a', Good a → Good a' → Good (a * a') := fun a a' ha ha' => by
    obtain ⟨o, ho⟩ := ha; obtain ⟨o', ho'⟩ := ha'
    refine ⟨o * o', ?_⟩
    rw [map_mul, show a * a' - K o * K o' = (a - K o) * a' + K o * (a' - K o') by ring]
    exact add_mem (Ideal.mul_mem_right a' _ ho) (Ideal.mul_mem_left _ (K o) ho')
  have gK : ∀ o, Good (K o) := fun o => ⟨o, by simp⟩
  have gX : ∀ u a, Good (h u a) := fun u a => by
    have := (hloc u)
    have hrad : (maximalIdeal X).map (h u) ≤ (Ideal.span {K π ^ 2}).radical := by
      rw [← Ideal.span_singleton_pow, Ideal.radical_pow _ two_ne_zero]
      refine Ideal.map_le_iff_le_comap.2 fun c hc => ?_
      obtain ⟨o, c', e⟩ := H (j u c)
      have m1 : h u c ∈ maximalIdeal B := map_nonunit (h u) c hc
      have m2 : K o ∈ maximalIdeal B := by
        have := sub_mem m1 (Ideal.mul_mem_right c' _ Kπm)
        rwa [show h u c - K π * c' = K o by show θB (j u c) - _ = _; rw [e]; ring] at this
      rw [Ideal.mem_comap, show h u c = θB (j u c) from rfl, e]
      exact add_mem (Krad fun hu => m2 (hu.map K)) (Ideal.le_radical (Ideal.mem_span_singleton.2 (dvd_mul_right _ _)))
    obtain ⟨m, hm⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad (IsNoetherian.noetherian _)
    obtain ⟨q, hq, hqa⟩ := hX.gen a m
    have hr : h u (a - q) ∈ Ideal.span {K π} * J := by
      have := hm (Ideal.map_pow (h u) (maximalIdeal X) m ▸ Ideal.mem_map_of_mem (h u) hqa)
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 this
      rw [hc, pow_two, mul_assoc]
      exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (J.mul_mem_right _ πJ)
    suffices hg : Good (h u q) by
      obtain ⟨o, ho⟩ := hg
      refine ⟨o, ?_⟩
      rw [show h u a - K o = h u (a - q) + (h u q - K o) by rw [map_sub]; ring]
      exact add_mem hr ho
    clear hqa hr
    induction hq using Algebra.adjoin_induction with
    | mem c hc =>
      obtain ⟨s, i, l, rfl⟩ := hc
      refine ⟨if i = l then 1 else 0, ?_⟩
      have e : h u (ρX s i l) - K (if i = l then 1 else 0) = ((ρX s).map (h u) - 1) i l := by
        simp [Matrix.sub_apply, Matrix.one_apply, apply_ite K]
      rw [e, hdρ]
      exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (DJ (Or.inr (Or.inr ⟨u, s, i, l, (hdρ u s i l).symm⟩)))
    | algebraMap o => rw [hlin]; exact gK o
    | add a a' _ _ ha ha' => rw [map_add]; exact gadd _ _ ha ha'
    | mul a a' _ _ ha ha' => rw [map_mul]; exact gmul _ _ ha ha'
  have solve : ∀ c o, b₀.f c = 0 → Good (K o + K π * c) → c ∈ J := fun c o hc hg => by
    obtain ⟨o', ho'⟩ := hg
    obtain ⟨d, hd, e⟩ := Ideal.mem_span_singleton_mul.1 ho'
    obtain ⟨r, hr⟩ := bval d
    have rm : r ∈ maximalIdeal (IntegerSubring₂ E') := IntegerSubring₂.not_isUnit.2 (by rw [← hr]; exact pt_lt b₀ (Jm hd))
    have : π * r = o - o' := Subtype.ext (by
      have := congrArg b₀.f e
      simp only [map_mul, map_sub, map_add, show ∀ y, b₀.f (K y) = (y : PadicAlgCl p) from b₀.lin, hr, hc, mul_zero, add_zero] at this
      simpa using this)
    have : c = d - K r := cancel (by
      rw [mul_sub, e, ← map_mul, this, map_sub]; ring)
    exact this ▸ sub_mem hd (KJ rm)
  have XJ : ∀ c, Xv c ∈ J := by
    rintro (⟨u, i⟩ | ⟨u, s⟩ | ⟨u, i⟩)
    · refine solve _ (t (u, i)) (bX' _) ?_
      have := gX u (φ (MvPowerSeries.X i))
      rwa [RingHom.comp_apply, hjX, θX'] at this
    · refine solve _ (xI s.1) (bX' _) ?_
      have := gX u s.1
      rwa [RingHom.comp_apply, show j u s.1 = g (Sum.inl (u, s)) from rfl, θg',
        show π * s' (Sum.inl (u, s)) = π from mul_one π] at this
    · obtain ⟨l, rfl⟩ : ∃ l, idx l = i := by
        have inj : Function.Injective (idx : Fin C.N → Fin C.N) := fun a b h => by
          unfold idx at h
          split_ifs at h with ha hb hb
          · exact ha.trans hb.symm
          · exact absurd (congrArg Fin.val h) (Nat.succ_ne_zero _).symm
          · exact absurd (congrArg Fin.val h) (Nat.succ_ne_zero _)
          · exact Fin.ext (Nat.succ.inj (congrArg Fin.val h))
        exact Finite.injective_iff_surjective.1 inj i
      have h1 : K (zK l) * Xv (Sum.inr (Sum.inr (u, idx l))) ∈ J := by
        have := sub_mem (DJ (show dz u l ∈ D from Or.inr (Or.inl ⟨u, l, (hdz u l).symm⟩))) (KJ (ezm l))
        simpa [dz] using this
      exact (J.unit_mul_mem_iff_mem ((zKu l).map K)).1 h1
  have rad : maximalIdeal B ≤ J := fun a ha => by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨r, hr⟩ := expands_zero f
    have h1 : Ideal.Quotient.mk Q (f - MvPowerSeries.C r) ∈ J :=
      (Ideal.span_le (I := J.comap (Ideal.Quotient.mk Q))).2 (Set.range_subset_iff.2 fun c => by simpa using XJ c) hr
    rw [map_sub] at h1
    have rm : r ∈ maximalIdeal (IntegerSubring₂ E') := fun hu => by
      have h2 := sub_mem ha (Jm h1)
      rw [sub_sub_cancel] at h2
      exact h2 (hu.map K)
    have h3 := add_mem h1 (KJ rm)
    rwa [show K r = Ideal.Quotient.mk Q (MvPowerSeries.C r) from rfl, sub_add_cancel] at h3
  obtain ⟨Z, i, inj, ilin, iloc, iD, inertiaGenerator, icont, idim⟩ := sub le B D hD ϖ (IntegerSubring₂.not_isUnit.2 hϖ.1) rad
  have iπ : i (algebraMap _ Z ϖ) = K π := ilin ϖ
  choose dρZ hdρZ using fun u s a l => iD (show dρ u s a l ∈ D from Or.inr (Or.inr ⟨u, s, a, l, (hdρ u s a l).symm⟩))
  choose dzZ hdzZ using fun u l => iD (show dz u l ∈ D from Or.inr (Or.inl ⟨u, l, (hdz u l).symm⟩))
  obtain ⟨dw, hdw⟩ := iD (show K ew ∈ D from Or.inl (by rw [← map_mul, ← hew, map_natCast]))
  let ρZ : I → 𝒦.fixingSubgroup → Mat (2 * C.b) Z := fun u s =>
    1 + Matrix.of fun a l => algebraMap _ Z ϖ * dρZ u s a l
  let zZ : I → Fin C.N → Z := fun u l => 1 + algebraMap _ Z ϖ * dzZ u l
  have eρ : ∀ u s, (ρZ u s).map i = (ρX s).map (h u) := fun u s => Matrix.ext fun a l => by
    have := hdρ u s a l
    rw [Matrix.sub_apply] at this
    simp [ρZ, Matrix.one_apply, apply_ite i, iπ, hdρZ, ← this]
  have ez' : ∀ u l, i (zZ u l) = zB u l := fun u l => by
    rw [map_add, map_one, map_mul, iπ, hdzZ, ← hdz]; ring
  have ρlift : ∀ u, IsLift (ρZ u) := fun u => by
    have hl := hX.lift.map (h u) (hloc u)
    refine ⟨fun a a' => Matrix.map_injective inj ?_, DomainFamilyAlgebra.isCont_mat.2 fun a l => icont _ ?_, fun s a l hu => ?_⟩
    · simp only [Matrix.map_mul, eρ]; exact hl.mul a a'
    · have := DomainFamilyAlgebra.isCont_mat.1 hl.cont a l
      convert this using 2 with s
      exact congrFun₂ (eρ u s) a l
    · refine hl.res s a l ?_
      have := hu.map i
      rwa [← DomainFamilyAlgebra.map_sub_one i, eρ] at this
  refine ⟨Z, (w₀ : Z), ρZ, zZ, ⟨ρlift, ?_, fun u l => ?_, fun u s a l => ?_, fun a m => ?_⟩, ?_, ?_, rfl, ?_⟩
  · have : (w₀ : Z) = algebraMap _ Z ϖ * dw := inj (by rw [map_natCast, map_mul, iπ, hdw, ← map_mul, ← hew, map_natCast])
    rw [this]
    refine Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) fun hu => Km ewm ?_
    rw [← hdw]; exact hu.map i
  · rw [show zZ u l - 1 = algebraMap _ Z ϖ * dzZ u l by simp [zZ]]
    refine Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) fun hu => dzm u l ?_
    rw [← hdzZ]; exact hu.map i
  · rw [show (ρZ u s - 1) a l = algebraMap _ Z ϖ * dρZ u s a l by simp [ρZ]]
    refine Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) fun hu => dρm u s a l ?_
    rw [← hdρZ]; exact hu.map i
  · obtain ⟨q, hq, hqa⟩ := inertiaGenerator a m
    refine ⟨q, Algebra.adjoin_mono ?_ hq, hqa⟩
    rintro c (e | ⟨u, l, e⟩ | ⟨u, s, a', l, e⟩)
    · exact Or.inl (inj (by rw [map_mul, iπ, e, map_natCast]))
    · exact Or.inr (Or.inl ⟨u, l, inj (by rw [map_mul, iπ, e, map_sub, map_one, ez'])⟩)
    · exact Or.inr (Or.inr ⟨u, s, a', l, inj (by rw [map_mul, iπ, e, ← DomainFamilyAlgebra.map_sub_one i, eρ])⟩)
  all_goals try
    have toZ : ∀ bb : B.Pt, ∃ bz : Z.Pt, bz.f = bb.f.comp i := fun bb => Z.exists_pt _ fun o => by
      rw [RingHom.comp_apply, ilin, bb.lin]; rfl
  · intro a ha
    refine inj ((B.dense _ fun bb _ => ?_).trans (map_zero i).symm)
    obtain ⟨bz, hbz⟩ := toZ bb
    refine (RingHom.congr_fun hbz a).symm.trans (ha bz ⟨w₀, by simp, hV.wt.1, hV.wt.2.1, fun u => ?_⟩)
    obtain ⟨xb, hxb⟩ := X.exists_pt (bb.f.comp (h u)) fun o => by rw [RingHom.comp_apply, hlin, bb.lin]
    have ept : pt (ρZ u) bz = pt ρX xb := funext fun s => Matrix.ext fun a l => by
      show bz.f (ρZ u s a l) = xb.f (ρX s a l)
      rw [hbz, hxb]
      exact congrArg bb.f (congrFun₂ (eρ u s) a l)
    rw [ept]
    refine ⟨hX.crys xb, ?_⟩
    obtain ⟨α, ⟨A, hA, eA⟩, e⟩ := Proots xb
    refine ⟨A, hA, eA.trans ?_⟩
    have eb : ∀ i', bb.f (θB (β u i')) = (p : PadicAlgCl p) ^ k * (ψ₀ i' * (1 + bb.f (K π) * bb.f (Xv (Sum.inr (Sum.inr (u, i')))))) := fun i' => by
      have := congrArg bb.f (θg' (Sum.inr (u, i')))
      rw [show g (Sum.inr (u, i')) = β u i' from rfl] at this
      rw [this, map_add, map_mul, map_mul K, map_mul, show v (Sum.inr (u, i')) = vr i' from rfl,
        show s' (Sum.inr (u, i')) = vr i' from rfl, show bb.f (K (vr i')) = (p : PadicAlgCl p) ^ k * ψ₀ i' from bb.lin _]
      ring
    have e' := congrArg (Polynomial.map (bb.f.comp θB)) (hjP u)
    rw [Polynomial.map_map, show (bb.f.comp θB).comp (j u) = xb.f by rw [hxb]; rfl, e, Polynomial.map_prod] at e'
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, RingHom.comp_apply, eb] at e'
    rw [prod_scale (pow_ne_zero k p0) _ _ e']
    refine Finset.prod_congr rfl fun i' _ => ?_
    have hz : (fun l => bz.f (zZ u l)) = fun l => basePointMarks C 𝒦 l * (1 + bb.f (K π) * bb.f (Xv (Sum.inr (Sum.inr (u, idx l))))) :=
      funext fun l => by
        rw [hbz, RingHom.comp_apply, ez']
        simp [zB, show ∀ y, bb.f (K y) = (y : PadicAlgCl p) from bb.lin, hzK]
    rw [hz, psiRoots_mul C 𝒦 w₀ (basePointMarks C 𝒦) (fun c => 1 + bb.f (K π) * bb.f (Xv (Sum.inr (Sum.inr (u, c))))) i']
  · obtain ⟨bz, hbz⟩ := toZ b₀
    refine ⟨bz, by simp, funext fun u => funext fun s => Matrix.ext fun a l => ?_, fun u l => ?_⟩
    · show bz.f (ρZ u s a l) = _
      rw [hbz, RingHom.comp_apply, congrFun₂ (eρ u s) a l |> (fun e : i (ρZ u s a l) = h u (ρX s a l) => e), hb]
      exact congrFun₂ (congrFun ex s) a l
    · rw [hbz, RingHom.comp_apply, ez']
      simp [zB, hzK, b₀.lin, bX', K]
  · refine le_trans ?_ (hdim.trans idim)
    have hd' := comp_dim C w₀ 𝒦 X ρX hX
    rw [φdim] at hd'
    have hn : C.N ^ 2 + Module.finrank ℚ_[p] 𝒦 * (C.N * (C.N - 1) / 2) ≤ n := by
      have := (Nat.cast_le (α := WithBot ℕ∞)).1 hd'
      omega
    exact Nat.cast_le.2 (Nat.succ_le_succ (by rw [crystallineFamilyDimension, Nat.card_prod, Nat.card_fin]; exact Nat.mul_le_mul_left _ hn))
end ArtinAllFieldsProofs.FiniteAlgebraDilation
