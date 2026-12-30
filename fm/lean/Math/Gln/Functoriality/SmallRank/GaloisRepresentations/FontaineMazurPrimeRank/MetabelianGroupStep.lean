import Mathlib
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.CyclicMatrices
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.CurveStepStatement
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.InverseTranspose
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.AdjointRationalConjugacy
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.RationalTransvections
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.IntermediateStatements
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
section

open scoped commutatorElement

namespace DworkFamily.F.Fr

theorem gs {Γ Q R E : Type} [Group Γ] [Group Q] [Group R] [Group E] (α : Γ →* Q) (β : Γ →* R) (ι : E →* Q)
    (Γ₁ : Subgroup Γ) (S0 : Set Γ) (c₀ : E) (h1 : ∀ g, ∃ e, α g = ι e) (h2 : ∀ e, ∃ g, α g = ι e)
    (nn : ∀ M : Subgroup E, M.Normal → (∀ B, ⁅c₀, B⁆ ∈ M) → M = ⊤)
    (hab : ∀ a b : Γ, ⁅a, b⁆ ∈ Γ₁) (hβ : ∀ a ∈ Γ₁, ∀ b ∈ Γ₁, β a * β b = β b * β a)
    (hconj : ∀ g ∈ S0, ∀ h, h * g * h⁻¹ ∈ S0) (g₀ : Γ) (hg₀ : g₀ ∉ Γ₁)
    (hc : ∀ g, g ∉ Γ₁ → α g = ι c₀ → g ∈ S0) (hk : ∀ g, α g = 1 → β g = 1 → g ∈ S0) :
    Subgroup.closure S0 = ⊤ := by
  have perf : commutator E = ⊤ := nn _ inferInstance fun B =>
    Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have step : ∀ S : Subgroup Γ, (∀ e, ∃ v ∈ S, α v = ι e) → ∀ e, ∃ v ∈ ⁅S, S⁆, α v = ι e := by
    intro S hS e
    let W : Subgroup E := ((⁅S, S⁆).map α).comap ι
    have hW : commutator E ≤ W := by
      refine Subgroup.commutator_le.2 fun a _ b _ => ?_
      obtain ⟨u, hu, eu⟩ := hS a
      obtain ⟨v, hv, ev⟩ := hS b
      refine ⟨⁅u, v⁆, Subgroup.commutator_mem_commutator hu hv, ?_⟩
      rw [map_commutatorElement, map_commutatorElement, eu, ev]
    have : e ∈ W := hW (perf ▸ Subgroup.mem_top e)
    obtain ⟨v, hv, ev⟩ := this
    exact ⟨v, hv, ev⟩
  let D1 : Subgroup Γ := ⁅(⊤ : Subgroup Γ), ⊤⁆
  let D2 : Subgroup Γ := ⁅D1, D1⁆
  have a0 : ∀ e, ∃ v ∈ (⊤ : Subgroup Γ), α v = ι e := fun e => by
    obtain ⟨g, hg⟩ := h2 e; exact ⟨g, Subgroup.mem_top _, hg⟩
  have a2 : ∀ e, ∃ v ∈ D2, α v = ι e := step _ (step _ a0)
  have d1 : D1 ≤ Γ₁ := Subgroup.commutator_le.2 fun a _ b _ => hab a b
  have d21 : D2 ≤ D1 := Subgroup.commutator_le_left _ _
  have d2 : ∀ v ∈ D2, β v = 1 := by
    have : D2 ≤ β.ker := Subgroup.commutator_le.2 fun a ha b hb => by
      rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
      exact hβ a (d1 ha) b (d1 hb)
    exact fun v hv => this hv
  let H : Subgroup Γ := Subgroup.closure S0
  have Hn : H.Normal := ⟨fun x hx h => by
    have : H ≤ H.comap (MulAut.conj h).toMonoidHom := (Subgroup.closure_le _).2 fun g hg =>
      Subgroup.subset_closure (by simpa using hconj g hg h)
    simpa using this hx⟩
  let M : Subgroup E := ((H ⊓ β.ker).map α).comap ι
  have Mn : M.Normal := ⟨fun x ⟨h, hh, e⟩ y => by
    obtain ⟨g, hg⟩ := h2 y
    refine ⟨g * h * g⁻¹, ⟨Hn.conj_mem _ hh.1 g, ?_⟩, ?_⟩
    · have : β h = 1 := hh.2
      simp [this]
    · simp [hg, e]⟩
  have lift : ∀ g, g ∉ Γ₁ → ∃ v ∈ D2, v * g ∈ S0 := by
    intro g hg
    obtain ⟨e, he⟩ := h1 g
    obtain ⟨v, hv, ev⟩ := a2 (c₀ * e⁻¹)
    refine ⟨v, hv, hc _ (fun h => hg ?_) ?_⟩
    · exact (Subgroup.mul_mem_cancel_left _ (d1 (d21 hv))).1 h
    · rw [map_mul, ev, he, map_mul, map_inv, inv_mul_cancel_right]
  have Mtop : M = ⊤ := by
    refine nn M Mn fun B => ?_
    obtain ⟨e₀, he₀⟩ := h1 g₀
    obtain ⟨v, hv, ev⟩ := a2 (c₀ * e₀⁻¹)
    have s : v * g₀ ∈ S0 := hc _ (fun h => hg₀ ((Subgroup.mul_mem_cancel_left _ (d1 (d21 hv))).1 h))
      (by rw [map_mul, ev, he₀, map_mul, map_inv, inv_mul_cancel_right])
    have eα : α (v * g₀) = ι c₀ := by rw [map_mul, ev, he₀, map_mul, map_inv, inv_mul_cancel_right]
    obtain ⟨w, hw, ew⟩ := a2 B
    refine ⟨⁅v * g₀, w⁆, ⟨?_, ?_⟩, ?_⟩
    · rw [commutatorElement_def]
      have h0 : v * g₀ ∈ H := Subgroup.subset_closure s
      have e : v * g₀ * w * (v * g₀)⁻¹ * w⁻¹ = (v * g₀) * (w * (v * g₀)⁻¹ * w⁻¹) := by group
      rw [e]
      exact H.mul_mem h0 (Hn.conj_mem _ (H.inv_mem h0) w)
    · show β ⁅v * g₀, w⁆ = 1
      rw [map_commutatorElement, d2 w hw, commutatorElement_one_right]
    · rw [map_commutatorElement, map_commutatorElement, eα, ew]
  have inM : ∀ e, ∃ h ∈ H, β h = 1 ∧ α h = ι e := fun e => by
    have : e ∈ M := Mtop ▸ Subgroup.mem_top e
    obtain ⟨h, hh, e'⟩ := this
    exact ⟨h, hh.1, hh.2, e'⟩
  have out : ∀ g, g ∉ Γ₁ → g ∈ H := by
    intro g hg
    obtain ⟨v, hv, s⟩ := lift g hg
    obtain ⟨e, he⟩ := h1 v
    obtain ⟨w, hw, bw, ew⟩ := inM e⁻¹
    have hx : w * (v * g) ∈ H := H.mul_mem hw (Subgroup.subset_closure s)
    have hk' : (w * (v * g))⁻¹ * g ∈ H := by
      refine Subgroup.subset_closure (hk _ ?_ ?_)
      · simp [ew, he]
      · simp [bw, d2 v hv]
    have : g = (w * (v * g)) * ((w * (v * g))⁻¹ * g) := by group
    rw [this]
    exact H.mul_mem hx hk'
  refine eq_top_iff.2 fun g _ => ?_
  by_cases hg : g ∈ Γ₁
  · have h3 : g * g₀ ∉ Γ₁ := fun h => hg₀ ((Subgroup.mul_mem_cancel_left _ hg).1 h)
    have : g = (g * g₀) * g₀⁻¹ := by group
    rw [this]
    exact H.mul_mem (out _ h3) (H.inv_mem (out _ hg₀))
  · exact out g hg
end DworkFamily.F.Fr
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial

noncomputable section
namespace DworkFamily.F.Fr
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.R DworkFamily.R.P DworkFamily.M.MonodromyDecompositionGroup
open DworkFamily.M.DworkMonodromyPermutation (tt_ne root_const)

theorem polarisation_matrix_of_rank_lt (brauerNesbittIrreducibleCase_holds : C.BrauerNesbittIrreducibleCase) {N n u q : ℕ} [Fact q.Prime] {j : Qb →+* Ql q} {J : Jac q j}
    (hP : Par N n u) (F : Fam N n u q j J) (hnq : n < q) (hI : IrG F) : MatrixPolarisation F := by
  intro h σ a ho ha hO hN
  obtain ⟨lam, l1, l2, l3, l4⟩ := F.polG h σ a ho ha hO hN
  have hc : ∀ g, g ∈ G0 N n u hP → h * g * h⁻¹ ∈ G0 N n u hP := fun g hg => conj_g0 hP ho hN hg
  let R : ↥(G0 N n u hP) →* GL (Fin n) (kl q) := MonoidHom.mk' (fun g => F.rhob g.1)
    (fun a b => F.mul _ _ a.2 b.2)
  let ρ₂ : ↥(G0 N n u hP) →* GL (Fin n) (kl q) := MonoidHom.mk' (fun g => F.rhob (h * g.1 * h⁻¹))
    (fun a b => by
      have := F.mul _ _ (hc _ a.2) (hc _ b.2)
      rw [← this]
      congr 1
      show h * (a.1 * b.1) * h⁻¹ = _
      group)
  let ρ₁ : ↥(G0 N n u hP) →* GL (Fin n) (kl q) := MonoidHom.mk' (fun g => sm (lam g.1) (tI (R g)))
    (fun a b => by
      show sm (lam (a.1 * b.1)) (tI (R (a * b))) = _
      rw [l1 _ _ a.2 b.2, map_mul, map_mul, scalarMul_mul])
  have hAC : IsAlgClosed (kl q) := ValuationSubring.isAlgClosed_residueField _
  have hch : ringChar (kl q) = q := by
    have : CharP (kl q) q := AutomorphicRepresentationsGL.LB.char_kl
    exact ringChar.eq _ _
  have h1v : ∀ x : ↥(G0 N n u hP), (ρ₁ x).val = ((lam x.1 : (kl q)ˣ) : kl q) • ((F.rhob x.1)⁻¹.val)ᵀ :=
    fun x => rfl
  obtain ⟨X, hX⟩ := brauerNesbittIrreducibleCase_holds (kl q) n _ ρ₁ ρ₂ (by rw [hch]; exact Or.inr hnq)
    (fun x => by
      rw [h1v, Matrix.trace_smul, Matrix.trace_transpose, smul_eq_mul]
      exact (l4 x.1 x.2).symm)
    (fun V hV => by
      refine orth_or {A | ∃ g, Geo g ∧ A = (F.rhob g).val} ?_ V ?_
      · intro W hW
        exact hI W (fun g hg v hv => hW _ ⟨g, hg, rfl⟩ v hv)
      · rintro _ ⟨g, hg, rfl⟩ v hv
        let x : ↥(G0 N n u hP) := ⟨g, geo_g0 hP hg⟩
        have hR : (F.rhob (x⁻¹).1)⁻¹ = F.rhob g := by
          have := map_inv R x
          show (R x⁻¹)⁻¹ = R x
          rw [this, inv_inv]
        have e := hV x⁻¹ v hv
        rw [h1v, hR, Matrix.smul_mulVec] at e
        have := V.smul_mem (((lam (x⁻¹).1)⁻¹ : (kl q)ˣ) : kl q) e
        rwa [smul_smul, Units.inv_mul, one_smul] at this)
  refine ⟨lam, X, l1, l2, l3, fun g hg => ?_⟩
  have := congrArg Units.val (hX ⟨g, hg⟩)
  rw [Units.val_mul, Units.val_mul, h1v] at this
  show (ρ₂ ⟨g, hg⟩).val = _ 
  rw [this, Matrix.mul_smul, Matrix.smul_mul]

section pf
variable {n p f : ℕ} {K : Type} [Field K] [Fact p.Prime] [CharP K p]

omit [Fact p.Prime] [CharP K p] in
lemma fix_pow' {M : Mat n K} (h : C.Fix p M) : C.Fix (p ^ f) M := fun i j => by
  induction f with
  | zero => simp
  | succ f ih => rw [pow_succ, pow_mul, ih, h i j]

omit [Fact p.Prime] [CharP K p] in
lemma pFix_pow_of_pFix {M : GL (Fin n) K} (h : IsProjRational p M) : IsProjRational (p ^ f) M := by
  obtain ⟨μ, hμ⟩ := h
  exact ⟨μ, fix_pow' hμ⟩

lemma pFix_pow_mul {M M' : GL (Fin n) K} (h : IsProjRational (p ^ f) M) (h' : IsProjRational (p ^ f) M') : IsProjRational (p ^ f) (M * M') := by
  obtain ⟨μ, hμ⟩ := h
  obtain ⟨ν, hν⟩ := h'
  refine ⟨μ * ν, ?_⟩
  have e : ((μ * ν : Kˣ) : K) • (M * M').val = ((μ : K) • M.val) * ((ν : K) • M'.val) := by
    rw [Units.val_mul, Units.val_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [e]
  exact fix_mul hμ hν

lemma pFix_pow_inv {M : GL (Fin n) K} (h : IsProjRational (p ^ f) M) : IsProjRational (p ^ f) M⁻¹ := by
  obtain ⟨μ, hμ⟩ := h
  obtain ⟨M', e⟩ := D.gl_smul μ M
  refine ⟨μ⁻¹, ?_⟩
  have h1 := fix_inv M' (e ▸ hμ)
  have e2 : (M'⁻¹).val = ((μ⁻¹ : Kˣ) : K) • M⁻¹.val := by
    apply D.inv_val_of
    rw [e, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    simp
  rwa [e2] at h1
end pf

section tr
variable {L : Fld} {S : Sg (kp L)} {n : ℕ}

structure TransportedGoursatDataFq {p l : ℕ} [Fact p.Prime] [Fact l.Prime] (q : ℕ) (Ap : PolarisedRepWithAdjoint S L n (kl p)) (Al : PolarisedRepWithAdjoint S L n (kl l)) : Prop where
  rat : ∀ h, S.σ h ∈ Gal L → IsProjRational q (Ap.ρ h)
  projFixedOutsideTransported : ∀ h, S.σ h ∉ Gal L → IsProjRational q (Ap.J h)
  sur : ∀ M : GL (Fin n) (kl p), IsProjRational q M → ∃ k, S.σ k = 1 ∧ ⇑(Ap.Ad k) = C.inn M.val
  goursat_joint_surjective : ∀ k₁ k₂, S.σ k₁ = 1 → S.σ k₂ = 1 → ∃ k, S.σ k = 1 ∧ Ap.Ad k = Ap.Ad k₁ ∧ Al.Ad k = Al.Ad k₂

def HasReferencePointFq {p : ℕ} [Fact p.Prime] (q : ℕ) (A B : PolarisedRepWithAdjoint S L n (kl p)) (p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)) (Hs : Set G) : Prop :=
  ∃ Z : GL (Fin n) (kl p), C.Fix q Z.val ∧
    ∀ g, MemPlaceDecompositionGroup p0 g → S.σ g ∈ Hs → ⇑(A.Ad g) ∘ C.inn Z.val = C.inn Z.val ∘ ⇑(B.Ad g)
end tr

theorem goursat_transport_Fq {N n u p l f : ℕ} [Fact p.Prime] [Fact l.Prime] {jp : Qb →+* Ql p} {jl : Qb →+* Ql l}
    {Jp : Jac p jp} {Jl : Jac l jl} (Fp : Fam N n u p jp Jp) (Fl : Fam N n u l jl Jl) (L : Fld) (c : Qb)
    (S : Sg (kp L)) (Θ : ConjugationTransport N n u L c S) (hP : Par N n u) (hf : 0 < f) (hnp : n < p)
    (hpn : ¬ p ^ f ≡ 1 [MOD n]) (GR : BigMonodromyGoursatFq Fp Fl (p ^ f)) :
    ∃ Y : GL (Fin n) (kl p), ∀ (Ap : PolarisedRepWithAdjoint S L n (kl p)) (Al : PolarisedRepWithAdjoint S L n (kl l)),
      (∀ h, Ap.ρ h = Y⁻¹ * Fp.rhob (Θ.g h) * Y) → (∀ h, Al.ρ h = 1⁻¹ * Fl.rhob (Θ.g h) * 1) → TransportedGoursatDataFq (p ^ f) Ap Al := by
  have : CharP (kl p) p := AutomorphicRepresentationsGL.LB.char_kl
  have pp : p.Prime := Fact.out
  have n0 : 0 < n := hP.np.pos
  have n2 : 2 ≤ n := hP.np.two_le
  have q1 : 1 ≤ p ^ f := Nat.one_le_pow _ _ pp.pos
  have hco := D.coprime_of hP.np hpn q1
  have hdv : ¬ p ∣ n := fun h => by have := Nat.le_of_dvd n0 h; omega
  obtain ⟨Y, hrat, hsl⟩ := GR.sl
  refine ⟨Y, fun Ap Al hAp hAl => ?_⟩
  have rat : ∀ h, S.σ h ∈ Gal L → IsProjRational (p ^ f) (Ap.ρ h) := by
    intro h hh
    obtain ⟨μ, hμ⟩ := hrat _ (Θ.in0 h hh)
    refine ⟨μ, ?_⟩
    rw [hAp h]
    simpa [Units.val_mul, Matrix.coe_units_inv] using hμ
  have big : ∀ A : GL (Fin n) (kl p), C.Fix (p ^ f) A.val → A.val.det = 1 →
      ∃ k, S.σ k = 1 ∧ C.inn (Ap.ρ k).val = C.inn A.val := by
    intro A hA hd
    obtain ⟨g, hg, hi⟩ := hsl A hA hd
    obtain ⟨k, hk, rfl⟩ := Θ.geo' g hg
    refine ⟨k, hk, ?_⟩
    have h1 : C.inn (Fp.rhob (Θ.g k)).val = C.inn (Y * A * Y⁻¹).val := by
      simpa [Units.val_mul, Matrix.coe_units_inv] using hi
    have h2 := D.innerAut_conj_congr Y _ _ h1
    rw [hAp k, h2]
    congr 2
    group
  have one : (1 : G) ∈ Gal L := (Gal L).one_mem
  refine ⟨rat, ?_, ?_, ?_⟩
  · intro h hout
    have key := C.projective_normaliser_SL p (kl p) n f (Ap.J h) hf n2 hdv ?_
    · simpa [IsProjRational] using key
    intro A hA hd
    let B : GL (Fin n) (kl p) := ⟨(A⁻¹).valᵀ, A.valᵀ, by
      rw [← Matrix.transpose_mul]; simp, by rw [← Matrix.transpose_mul]; simp⟩
    have hBf : C.Fix (p ^ f) B.val := fun i j => fix_inv A hA j i
    have hBd : B.val.det = 1 := by
      have h1 : (A⁻¹).val.det * A.val.det = 1 := by
        rw [← Matrix.det_mul]; simp
      show ((A⁻¹).valᵀ).det = 1
      rw [Matrix.det_transpose]
      rwa [hd, mul_one] at h1
    obtain ⟨k, hk, hi⟩ := big B hBf hBd
    obtain ⟨c', hc⟩ := ((C.scale₃ n (kl p) (Ap.ρ k) B 1 1 n0).1 hi)
    have hinv : ((Ap.ρ k)⁻¹).val = ((c'⁻¹ : (kl p)ˣ) : kl p) • A.valᵀ := by
      apply D.inv_val_of
      rw [hc, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
      have : B.val * A.valᵀ = 1 := B.val_inv ▸ rfl
      rw [this]; simp
    have hkin : S.σ k ∈ Gal L := hk ▸ one
    have hcin : S.σ (h * k * h⁻¹) ∈ Gal L := by
      simp [map_mul, map_inv, hk, one]
    obtain ⟨μ, hμ⟩ := rat _ hcin
    rw [Ap.pol h k hout hkin, hinv, Matrix.transpose_smul, Matrix.transpose_transpose] at hμ
    refine ⟨μ * Ap.lam k * c'⁻¹, ?_⟩
    convert hμ using 1
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Units.val_mul, mul_assoc]
  · rintro M ⟨μ, hμ⟩
    have hdet0 : ((μ : kl p) • M.val).det ≠ 0 := by
      rw [Matrix.det_smul]
      have : M.val.det ≠ 0 := by
        have := (Matrix.isUnit_iff_isUnit_det _).1 M.isUnit
        exact this.ne_zero
      exact mul_ne_zero (pow_ne_zero _ μ.ne_zero) this
    obtain ⟨e, e0, ep, en⟩ := exists_root_frobenius_pow_eq (p ^ f) n q1 hco _ hdet0 (fix_det hμ)
    let eu : (kl p)ˣ := Units.mk0 e e0
    obtain ⟨A, hAv⟩ := D.gl_smul (eu⁻¹ * μ) M
    have hAe : A.val = ((eu⁻¹ : (kl p)ˣ) : kl p) • ((μ : kl p) • M.val) := by
      rw [hAv, smul_smul]; simp
    have hAf : C.Fix (p ^ f) A.val := by
      rw [hAe]
      exact Fr.fix_smul hμ (by simp [eu, ep])
    have hAd : A.val.det = 1 := by
      rw [hAe, Matrix.det_smul, ← en, Fintype.card_fin]
      simp [eu, e0]
    obtain ⟨k, hk, hi⟩ := big A hAf hAd
    refine ⟨k, hk, ?_⟩
    rw [Ap.adi k (hk ▸ one), hi]
    exact D.innerAut_units_smul A M _ hAv
  · intro k₁ k₂ h₁ h₂
    obtain ⟨g, hg, e₁, e₂⟩ := GR.goursat_joint_surjective _ _ (Θ.geo k₁ h₁) (Θ.geo k₂ h₂)
    obtain ⟨k, hk, rfl⟩ := Θ.geo' g hg
    refine ⟨k, hk, ?_, ?_⟩
    · apply DFunLike.coe_injective
      rw [Ap.adi k (hk ▸ one), Ap.adi k₁ (h₁ ▸ one), hAp, hAp]
      exact D.innerAut_conj_congr Y _ _ e₁
    · apply DFunLike.coe_injective
      rw [Al.adi k (hk ▸ one), Al.adi k₂ (h₂ ▸ one), hAl, hAl]
      exact D.innerAut_conj_congr 1 _ _ e₂

end DworkFamily.F.Fr
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial

noncomputable section
namespace DworkFamily.F.Fr
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.R DworkFamily.R.P DworkFamily.M.MonodromyDecompositionGroup
open DworkFamily.M.DworkMonodromyPermutation (tt_ne root_const)

section key
variable {L : Fld} {S : Sg (kp L)} {n p f : ℕ} [Fact p.Prime]

lemma exists_geometric_adjoint_factor_Fq (hc : CharP (kl p) p) (A B : PolarisedRepWithAdjoint S L n (kl p))
    (hr : ∀ h, S.σ h ∈ Gal L → IsProjRational (p ^ f) (A.ρ h)) (hj : ∀ h, S.σ h ∉ Gal L → IsProjRational (p ^ f) (A.J h))
    (hr' : ∀ h, S.σ h ∈ Gal L → IsProjRational (p ^ f) (B.ρ h)) (hj' : ∀ h, S.σ h ∉ Gal L → IsProjRational (p ^ f) (B.J h))
    (sur : ∀ M : GL (Fin n) (kl p), IsProjRational (p ^ f) M → ∃ k, S.σ k = 1 ∧ ⇑(A.Ad k) = C.inn M.val)
    (h : FunctionFieldGaloisGroup (kp L)) : ∃ k, S.σ k = 1 ∧ A.Ad h = A.Ad k * B.Ad h := by
  by_cases hi : S.σ h ∈ Gal L
  · obtain ⟨k, hk, hA⟩ := sur (A.ρ h * (B.ρ h)⁻¹) (pFix_pow_mul (hr h hi) (pFix_pow_inv (hr' h hi)))
    refine ⟨k, hk, Equiv.ext fun x => ?_⟩
    have e := C.InnerOuterScalars.innerConj_mul_eq_comp (A.ρ h * (B.ρ h)⁻¹) (B.ρ h)
    rw [inv_mul_cancel_right] at e
    have e2 := congrFun e x
    rw [Equiv.Perm.mul_apply, A.adi h hi |> fun t => congrFun t x, hA, B.adi h hi]
    exact e2
  · obtain ⟨k, hk, hA⟩ := sur (A.J h * (B.J h)⁻¹) (pFix_pow_mul (hj h hi) (pFix_pow_inv (hj' h hi)))
    refine ⟨k, hk, Equiv.ext fun x => ?_⟩
    have e := C.InnerOuterScalars.innerAut_comp_outerAut (A.J h * (B.J h)⁻¹) (B.J h)
    rw [inv_mul_cancel_right] at e
    have e2 := congrFun e x
    rw [Equiv.Perm.mul_apply, A.adjoint_eq_outer h hi |> fun t => congrFun t x, hA, B.adjoint_eq_outer h hi]
    exact e2.symm

theorem exists_geometric_intertwiner_Fq {l : ℕ} [Fact l.Prime] (Ap Bp : PolarisedRepWithAdjoint S L n (kl p))
    (Al Bl : PolarisedRepWithAdjoint S L n (kl l)) (p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)) (hG : TransportedGoursatDataFq (p ^ f) Ap Al)
    (hr : ∀ h, S.σ h ∈ Gal L → IsProjRational (p ^ f) (Bp.ρ h))
    (hj : ∀ h, S.σ h ∉ Gal L → IsProjRational (p ^ f) (Bp.J h)) (hB : ∀ h h', MemPlaceDecompositionGroup p0 h' → S.σ h' = S.σ h → Bl.Ad h = Al.Ad h') :
    (∀ h, ∃ k, S.σ k = 1 ∧ Ap.Ad h = Ap.Ad k * Bp.Ad h ∧ Al.Ad h = Al.Ad k * Bl.Ad h) ∧
    ∀ Hs, HasReferencePointFq (p ^ f) Ap Bp p0 Hs → ∃ k, S.σ k = 1 ∧ Al.Ad k = 1 ∧ ∀ g, MemPlaceDecompositionGroup p0 g → S.σ g ∈ Hs →
      Ap.Ad g * Ap.Ad k = Ap.Ad k * Bp.Ad g ∧ Al.Ad g * Al.Ad k = Al.Ad k * Bl.Ad g := by
  have hc : CharP (kl p) p := AutomorphicRepresentationsGL.LB.char_kl
  refine ⟨fun h => ?_, fun Hs hz => ?_⟩
  · obtain ⟨k₁, hk₁, e₁⟩ := exists_geometric_adjoint_factor_Fq hc Ap Bp hG.rat hG.projFixedOutsideTransported hr hj hG.sur h
    obtain ⟨h', hst, hσ⟩ := S.lift 0 p0 (S.σ h) (S.mem h) (map_zero _)
    have hk₂ : S.σ (h * h'⁻¹) = 1 := by rw [map_mul, map_inv, hσ, mul_inv_cancel]
    obtain ⟨k, hk, ha, hl⟩ := hG.goursat_joint_surjective k₁ (h * h'⁻¹) hk₁ hk₂
    refine ⟨k, hk, by rw [ha]; exact e₁, ?_⟩
    rw [hl, hB h h' hst hσ, map_mul, map_inv, inv_mul_cancel_right]
  · obtain ⟨Z, hZf, hZ⟩ := hz
    obtain ⟨k₁, hk₁, e₁⟩ := hG.sur Z ⟨1, by simpa using hZf⟩
    obtain ⟨k, hk, ha, hl⟩ := hG.goursat_joint_surjective k₁ 1 hk₁ (map_one _)
    have hl1 : Al.Ad k = 1 := by rw [hl, map_one]
    refine ⟨k, hk, hl1, fun g hs hm => ⟨Equiv.ext fun x => ?_, ?_⟩⟩
    · have e := congrFun (hZ g hs hm) x
      simp only [Function.comp_apply] at e
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ha, congrFun e₁]
      rw [congrFun e₁]
      exact e
    · rw [hl1, mul_one, one_mul]
      exact (hB g g hs rfl).symm
end key

open DworkFamily.R.I in
theorem reference_point_complex_conj_Fq {N n p f : ℕ} [Fact p.Prime] {L : Fld} {S : Sg (kp L)} {c : Qb} {R : Qb → Qb → Rep n (Ol p)}
    {om : G →* (kl p)ˣ} (A B : PolarisedRepWithAdjoint S L n (kl p)) {ρb : Rep n (kl p)} (p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)) (s : G)
    (hN : 0 < N) (hc : c ≠ 0) (hf : 0 < f) (hn : Odd n) (hp : p ≠ 2) (cm : CM (kp L) L) (tf : IsTransportedFamily A N c R om)
    (tg : IsTargetRep B ρb om) (hJA : ∀ h, S.σ h ∉ Gal L → IsProjRational (p ^ f) (A.J h))
    (hJB : ∀ h, S.σ h ∉ Gal L → IsProjRational (p ^ f) (B.J h)) (hs : EllipticTateModule.IsComplexConjugation₄ s) : HasReferencePointFq (p ^ f) A B p0 {s} := by
  have : CharP (kl p) p := AutomorphicRepresentationsGL.LB.char_kl
  have : IsAlgClosed (kl p) := ValuationSubring.isAlgClosed_residueField _
  by_cases hex : ∃ g0, MemPlaceDecompositionGroup p0 g0 ∧ S.σ g0 = s
  swap
  · exact ⟨1, by simpa using Fr.fix_one (p := p) (f := f), fun g hg hσ => (hex ⟨g, hg, hσ⟩).elim⟩
  obtain ⟨g0, hg0, hσ0⟩ := hex
  obtain ⟨φ, hφ⟩ := id hs
  have hconj : GreenbergWilesCohomology.Conj s := ⟨φ, fun x => by rw [hφ]; rfl⟩
  have hout : S.σ g0 ∉ Gal L := hσ0 ▸ cm.cx s hconj
  have hs2 : s * s = 1 := AlgEquiv.ext fun z => φ.injective (by
    show φ (s (s z)) = φ z
    rw [hφ, hφ, star_star])
  have hσ2 : S.σ (g0 * g0) = 1 := by rw [map_mul, hσ0, hs2]
  have h2 : (2 : kl p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : kl p) = 0 := by exact_mod_cast h
    rw [CharP.cast_eq_zero_iff (kl p) p] at h'
    exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 h')
  have sA := sym_J A hout (adjoint_eq_one_at_zero_place tf hN hc cm (st_mul hg0 hg0) hσ2) h2 hn
  have sB := sym_J B hout (targetRep_adjoint_eq_one tg hσ2) h2 hn
  obtain ⟨μA, hFA⟩ := hJA g0 hout
  obtain ⟨μB, hFB⟩ := hJB g0 hout
  have dA := unit_det (A.J g0)
  have dB := unit_det (B.J g0)
  have dsm : ∀ (μ : (kl p)ˣ) (J : Mat n (kl p)), IsUnit J.det → ((μ : kl p) • J).det ≠ 0 := by
    intro μ J hJ
    rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ μ.ne_zero) hJ.ne_zero
  obtain ⟨Y, ν, hY, hdet, hν, -, hYJ⟩ := C.sym p (kl p) n f ((μB : kl p) • (B.J g0).val) ((μA : kl p) • (A.J g0).val)
    hp hf hn hFB hFA (by rw [Matrix.transpose_smul, sB])
    (by rw [Matrix.transpose_smul, sA]) (dsm _ _ dB) (dsm _ _ dA)
  have hYu : IsUnit Y.det := isUnit_iff_ne_zero.2 hdet
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero Y hdet, hY, fun g hg hσ => ?_⟩
  have hσ' : S.σ (g0⁻¹ * g) = 1 := by rw [map_mul, map_inv, hσ0, hσ, inv_mul_cancel]
  rw [ad_eq A (adjoint_eq_one_at_zero_place tf hN hc cm (st_mul (st_inv hg0) hg) hσ'), ad_eq B (targetRep_adjoint_eq_one tg hσ'),
    A.adjoint_eq_outer g0 hout, B.adjoint_eq_outer g0 hout]
  have eZ : (Matrix.GeneralLinearGroup.mkOfDetNeZero Y hdet).val = Y := rfl
  rw [eZ]
  funext M
  simp only [Function.comp]
  rw [innerAut_outerAut Y _ hYu M]
  have hu : IsUnit (Y * (B.J g0).val * Yᵀ).det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact (hYu.mul dB).mul hYu
  have e1 : C.out (Y * (B.J g0).val * Yᵀ) = C.out (A.J g0).val := by
    rw [← out_smul _ hu μB.ne_zero]
    have : (μB : kl p) • (Y * (B.J g0).val * Yᵀ) = ν • (μA : kl p) • (A.J g0).val := by
      rw [← hYJ]; simp
    rw [this, smul_smul, out_smul _ dA (mul_ne_zero hν μA.ne_zero)]
  rw [e1]
end DworkFamily.F.Fr
end
end
section

open scoped Matrix Classical commutatorElement
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DworkFamily.F.Fr
open DworkFamily.R

section ad
variable {n : ℕ} {K : Type} [Field K]

lemma inner_one_apply (M : Mat n K) : C.inn (1 : Mat n K) M = M := by simp [C.inn]

def adg : GL (Fin n) K →* Equiv.Perm (Mat n K) where
  toFun X := ⟨C.inn X.val, C.inn X⁻¹.val, fun M => by
      show (C.inn X⁻¹.val ∘ C.inn X.val) M = M
      rw [H.inn_comp_inn, inv_mul_cancel, Units.val_one]; exact inner_one_apply M, fun M => by
      show (C.inn X.val ∘ C.inn X⁻¹.val) M = M
      rw [H.inn_comp_inn, mul_inv_cancel, Units.val_one]; exact inner_one_apply M⟩
  map_one' := by
    apply Equiv.ext; intro M
    show C.inn (1 : GL (Fin n) K).val M = M
    rw [Units.val_one]; exact inner_one_apply M
  map_mul' A B := by
    apply Equiv.ext; intro M
    show C.inn (A * B).val M = (C.inn A.val ∘ C.inn B.val) M
    rw [H.inn_comp_inn]

lemma coe_adg_eq_inn (X : GL (Fin n) K) : ⇑(adg X) = C.inn X.val := rfl

lemma adg_eq_of_eq_smul {A M : GL (Fin n) K} (c : Kˣ) (h : A.val = (c : K) • M.val) : adg A = adg M :=
  DFunLike.coe_injective (D.innerAut_units_smul A M c h)

lemma conj_aux {Q : Type} [Group Q] {a a' b b' z : Q} (h : b * z = z * a) :
    (b' * b * b'⁻¹) * (b' * z * a'⁻¹) = (b' * z * a'⁻¹) * (a' * a * a'⁻¹) := by
  calc (b' * b * b'⁻¹) * (b' * z * a'⁻¹) = b' * (b * z) * a'⁻¹ := by group
    _ = (b' * z * a'⁻¹) * (a' * a * a'⁻¹) := by rw [h]; group
end ad

section main
variable {n p f : ℕ} {K : Type} [Field K] [IsAlgClosed K] [Fact p.Prime] [CharP K p]

def S0 {G' : Type} (q : ℕ) (Γ : Set G') (ρ τ : G' → GL (Fin n) K) : Set G' :=
  {g | g ∈ Γ ∧ ∃ Z : GL (Fin n) K, C.Fix q Z.val ∧ adg (τ g) * adg Z = adg Z * adg (ρ g)}

theorem gen_all {G' : Type} [Group G'] (hn : n.Prime) (h2 : n ≠ 2) (hnp : n < p) (hf : 0 < f)
    (hq1 : ¬ p ^ f ≡ 1 [MOD n]) (hp1 : ¬ p ≡ 1 [MOD n]) (Γ Γ₁ : Subgroup G') (ρ τ : G' → GL (Fin n) K)
    (hρ : ∀ a ∈ Γ, ∀ b ∈ Γ, ρ (a * b) = ρ a * ρ b) (hτ : ∀ a ∈ Γ, ∀ b ∈ Γ, τ (a * b) = τ a * τ b)
    (rρ : ∀ g ∈ Γ, IsProjRational (p ^ f) (ρ g)) (rτ : ∀ g ∈ Γ, IsProjRational (p ^ f) (τ g))
    (Yb : GL (Fin n) K) (b1 : ∀ g ∈ Γ, ∃ μ : Kˣ, C.Fix p ((μ : K) • (Yb⁻¹ * ρ g * Yb).val))
    (b2 : ∀ A : GL (Fin n) K, C.Fix p A.val → A.val.det = 1 → ∃ g ∈ Γ, ∃ μ : Kˣ, (ρ g).val = (μ : K) • (Yb * A * Yb⁻¹).val)
    (hab : ∀ a ∈ Γ, ∀ b ∈ Γ, ⁅a, b⁆ ∈ Γ₁)
    (hβ : ∀ a ∈ Γ, a ∈ Γ₁ → ∀ b ∈ Γ, b ∈ Γ₁ → adg (τ a) * adg (τ b) = adg (τ b) * adg (τ a))
    (g₀ : G') (hg₀ : g₀ ∈ Γ) (hg₁ : g₀ ∉ Γ₁) (hcy : ∀ g ∈ Γ, g ∉ Γ₁ → HasCyclicVectorScalarPower (τ g)⁻¹.val)
    (Kf : Subgroup G') (hK : S0 (p ^ f) (Γ : Set G') ρ τ ⊆ Kf) : Γ ≤ Kf := by
  have n0 := hn.pos
  haveI : NeZero n := ⟨n0.ne'⟩
  have ho : Odd n := hn.odd_of_ne_two h2
  have n3 : 3 ≤ n := by have := hn.two_le; omega
  have pp : p.Prime := Fact.out
  have hco := D.coprime_of hn hp1 pp.one_le
  have hcoq := D.coprime_of hn hq1 (Nat.one_le_pow _ _ pp.pos)
  have hnq : n < p ^ f := lt_of_lt_of_le hnp (Nat.le_self_pow hf.ne' p)
  let ρm : ↥Γ →* GL (Fin n) K := MonoidHom.mk' (fun g => ρ g.1) fun a b => hρ _ a.2 _ b.2
  let τm : ↥Γ →* GL (Fin n) K := MonoidHom.mk' (fun g => τ g.1) fun a b => hτ _ a.2 _ b.2
  let α : ↥Γ →* Equiv.Perm (Mat n K) := adg.comp ρm
  let β : ↥Γ →* Equiv.Perm (Mat n K) := adg.comp τm
  let ι : ↥(PrimeFieldSpecialLinear n p K) →* Equiv.Perm (Mat n K) := adg.comp
    ((MulAut.conj Yb).toMonoidHom.comp (PrimeFieldSpecialLinear n p K).subtype)
  have ιa : ∀ e, ι e = adg (Yb * e.1 * Yb⁻¹) := fun e => rfl
  let pe : ↥(PrimeFieldSpecialLinear n p K) := ⟨pg n K ho, fix_cyclicShiftMatrix (K := K) (p ^ 1) (by simpa using pp.pos), det_cyclicShiftMatrix n ho⟩
  let S1 : Set ↥Γ := {g | g.1 ∈ S0 (p ^ f) (Γ : Set G') ρ τ}
  have top : Subgroup.closure S1 = ⊤ := by
    refine gs α β ι (Γ₁.comap Γ.subtype) S1 pe⁻¹ ?_ ?_ ?_ (fun a b => hab _ a.2 _ b.2) ?_ ?_ ⟨g₀, hg₀⟩ hg₁ ?_ ?_
    · intro g
      obtain ⟨μ, hμ⟩ := b1 g.1 g.2
      have hμ1 : C.Fix (p ^ 1) ((μ : K) • (Yb⁻¹ * ρ g.1 * Yb).val) := by simpa using hμ
      have hdet0 : ((μ : K) • (Yb⁻¹ * ρ g.1 * Yb).val).det ≠ 0 := by
        rw [Matrix.det_smul]
        exact mul_ne_zero (pow_ne_zero _ μ.ne_zero)
          ((Matrix.isUnit_iff_isUnit_det _).1 (Yb⁻¹ * ρ g.1 * Yb).isUnit).ne_zero
      obtain ⟨e, e0, ep, en⟩ := exists_root_frobenius_pow_eq p n pp.one_le hco _ hdet0 (by simpa using fix_det hμ1)
      let eu : Kˣ := Units.mk0 e e0
      obtain ⟨A, hAv⟩ := D.gl_smul (eu⁻¹ * μ) (Yb⁻¹ * ρ g.1 * Yb)
      have hAe : A.val = ((eu⁻¹ : Kˣ) : K) • ((μ : K) • (Yb⁻¹ * ρ g.1 * Yb).val) := by
        rw [hAv, smul_smul]; simp
      have hAf : C.Fix (p ^ 1) A.val := by
        rw [hAe]
        exact Fr.fix_smul hμ1 (by simp [eu, ep])
      have hAd : A.val.det = 1 := by
        rw [hAe, Matrix.det_smul, ← en, Fintype.card_fin]
        simp [eu, e0]
      refine ⟨⟨A, hAf, hAd⟩, ?_⟩
      rw [ιa]
      refine (adg_eq_of_eq_smul (eu⁻¹ * μ) ?_).symm
      have e2 : (Yb * A * Yb⁻¹).val = Yb.val * A.val * Yb⁻¹.val := by simp [Units.val_mul]
      rw [e2, hAv, Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      have e3 : Yb.val * (Yb⁻¹ * ρ g.1 * Yb).val * Yb⁻¹.val = (ρ g.1).val := by
        rw [← Units.val_mul, ← Units.val_mul]
        congr 1
        group
      exact e3
    · intro e
      obtain ⟨g, hg, μ, h⟩ := b2 e.1 (by simpa using e.2.1) e.2.2
      exact ⟨⟨g, hg⟩, adg_eq_of_eq_smul μ h⟩
    · intro M Mn hM
      have h3 := nn_sl (p := p) ho n3 (M.map (PrimeFieldSpecialLinear n p K).subtype) ?_ ?_
      · refine eq_top_iff.2 fun x _ => ?_
        obtain ⟨y, hy, e⟩ := h3 x.2
        rwa [show y = x from Subtype.ext e] at hy
      · rintro _ ⟨g, hg, rfl⟩ y hy
        exact ⟨(⟨y, hy⟩ : ↥(PrimeFieldSpecialLinear n p K)) * g * (⟨y, hy⟩ : ↥(PrimeFieldSpecialLinear n p K))⁻¹, Mn.conj_mem g hg _, rfl⟩
      · intro B hB
        have h := M.inv_mem (Mn.conj_mem _ (hM ⟨B, hB⟩) pe)
        refine ⟨_, h, ?_⟩
        have e : (pe * ⁅pe⁻¹, (⟨B, hB⟩ : ↥(PrimeFieldSpecialLinear n p K))⁆ * pe⁻¹)⁻¹ = ⁅pe, (⟨B, hB⟩ : ↥(PrimeFieldSpecialLinear n p K))⁆ := by
          simp only [commutatorElement_def]; group
        rw [e]
        rfl
    · exact fun a ha b hb => hβ _ a.2 ha _ b.2 hb
    · rintro g ⟨-, Z, hZ, e⟩ h
      have r1 : IsProjRational (p ^ f) (τm h * Z * (ρm h)⁻¹) :=
        pFix_pow_mul (pFix_pow_mul (rτ _ h.2) ⟨1, by simpa using hZ⟩) (pFix_pow_inv (rρ _ h.2))
      obtain ⟨μ, hμ⟩ := r1
      obtain ⟨Z2, hv⟩ := D.gl_smul μ (τm h * Z * (ρm h)⁻¹)
      refine ⟨(h * g * h⁻¹).2, Z2, hv ▸ hμ, ?_⟩
      rw [adg_eq_of_eq_smul μ hv]
      have eβ : adg (τ (h * g * h⁻¹).1) = β h * β g * (β h)⁻¹ := by
        show β (h * g * h⁻¹) = _
        simp [map_mul, map_inv]
      have eα : adg (ρ (h * g * h⁻¹).1) = α h * α g * (α h)⁻¹ := by
        show α (h * g * h⁻¹) = _
        simp [map_mul, map_inv]
      have eZ : adg (τm h * Z * (ρm h)⁻¹) = β h * adg Z * (α h)⁻¹ := by
        simp [map_mul, map_inv, α, β]
      rw [eβ, eα, eZ]
      exact conj_aux e
    · intro g hg1 hα
      have hi : C.inn (ρ g.1).val = C.inn (Yb * (pg n K ho)⁻¹ * Yb⁻¹).val := by
        have := congrArg DFunLike.coe hα
        exact this
      obtain ⟨c, hc⟩ := (C.scale₃ n K (ρ g.1) (Yb * (pg n K ho)⁻¹ * Yb⁻¹) 1 1 n0).1 hi
      have hinv : (ρ g.1)⁻¹.val = ((c⁻¹ : Kˣ) : K) • (Yb.val * (pg n K ho).val * Yb⁻¹.val) := by
        apply D.inv_val_of
        have e3 : (Yb * (pg n K ho)⁻¹ * Yb⁻¹).val * (Yb.val * (pg n K ho).val * Yb⁻¹.val) = 1 := by
          rw [← Units.val_mul, ← Units.val_mul, ← Units.val_mul, show Yb * (pg n K ho)⁻¹ * Yb⁻¹ * (Yb * pg n K ho * Yb⁻¹) = 1 by group]
          rfl
        rw [hc, Matrix.smul_mul, Matrix.mul_smul, smul_smul, e3]
        simp
      have c1 : HasCyclicVectorScalarPower (ρ g.1)⁻¹.val := by
        rw [hinv]
        exact hasCyclicVectorScalarPower_smul (Units.ne_zero _) (hasCyclicVectorScalarPower_conj Yb (cy_Pm_of_prime hn))
      obtain ⟨Z, hZ, e⟩ := rc hf n0 hcoq hnq (τ g.1)⁻¹ (ρ g.1)⁻¹ (hcy _ g.2 hg1) c1 (pFix_pow_inv (rτ _ g.2))
        (pFix_pow_inv (rρ _ g.2))
      refine ⟨g.2, Z, hZ, ?_⟩
      have e1 : (adg (τ g.1))⁻¹ * adg Z = adg Z * (adg (ρ g.1))⁻¹ := by
        rw [← map_inv, ← map_inv]
        apply DFunLike.coe_injective
        exact e
      calc adg (τ g.1) * adg Z = adg (τ g.1) * (adg Z * (adg (ρ g.1))⁻¹) * adg (ρ g.1) := by group
        _ = adg Z * adg (ρ g.1) := by rw [← e1]; group
    · intro g h1 h2
      have a1 : adg (ρ g.1) = 1 := h1
      have a2 : adg (τ g.1) = 1 := h2
      exact ⟨g.2, 1, by simpa using Fr.fix_one (K := K) (n := n) (p := p) (f := f), by simp [a1, a2]⟩
  intro g hg
  have h3 : Subgroup.closure S1 ≤ Kf.comap Γ.subtype :=
    (Subgroup.closure_le _).2 fun x hx => hK hx
  exact h3 (top ▸ Subgroup.mem_top (⟨g, hg⟩ : ↥Γ))
end main
end DworkFamily.F.Fr
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DworkFamily.F.Fr
open DworkFamily.R

variable {n : ℕ} {Kt : Type} [Field Kt]

theorem aux1 (cheb : TotallyRealModularity.ChebotarevDegreeOne₂) (q : ℕ) (L E : Fld) (fL : FiniteDimensional ℚ L) (fE : FiniteDimensional ℚ E)
    (hLE : L ≤ E) (ρ τ : G → GL (Fin n) Kt) (hρ : IsHom (Gal L) ρ) (hτ : IsHom (Gal L) τ)
    (hE : ∀ g ∈ Gal E, adg (ρ g) = 1 ∧ adg (τ g) = 1) (g : G) (hg : g ∈ S0 q (Gal L : Set G) ρ τ) :
    ∃ P : Ideal Zb, P.IsMaximal ∧ Dec P ≤ Gal L ∧
      (∃ Z : GL (Fin n) Kt, C.Fix q Z.val ∧ ∀ s ∈ Dec P, adg (τ s) * adg Z = adg Z * adg (ρ s)) ∧
      ∃ φ, IsFrob L P φ ∧ φ⁻¹ * g ∈ Gal E := by
  obtain ⟨hgL, Z, hZ, e⟩ := hg
  have : NumberField L := ⟨⟩
  obtain ⟨P, hP, -, hD, hI, φ, hF, hφ⟩ := cheb L E hLE fE g hgL ∅
  have : P.IsMaximal := hP
  refine ⟨P, hP, hD, ⟨Z, hZ, fun s hs => ?_⟩, φ, hF, hφ⟩
  have hEL := Gal_anti hLE
  obtain ⟨j, i, hi, n0, hn0, rfl⟩ := CharactersWithLocalConditions.cyc E hLE hF (hD hs) hs
  let ρm : ↥(Gal L) →* Equiv.Perm (Mat n Kt) := adg.comp (MonoidHom.mk' (fun g => ρ g.1) fun a b => hρ _ a.2 _ b.2)
  let τm : ↥(Gal L) →* Equiv.Perm (Mat n Kt) := adg.comp (MonoidHom.mk' (fun g => τ g.1) fun a b => hτ _ a.2 _ b.2)
  have hφL : φ ∈ Gal L := hF.1
  let φ' : ↥(Gal L) := ⟨φ, hφL⟩
  let g' : ↥(Gal L) := ⟨g, hgL⟩
  let e' : ↥(Gal L) := ⟨φ⁻¹ * g, hEL hφ⟩
  let i' : ↥(Gal L) := ⟨i, hi.2⟩
  let n' : ↥(Gal L) := ⟨n0, hEL hn0⟩
  have hgφ : g' = φ' * e' := Subtype.ext (by simp [g', φ', e'])
  have r1 : ρm e' = 1 := (hE _ hφ).1
  have t1 : τm e' = 1 := (hE _ hφ).2
  have r2 : ρm i' = 1 := (hE _ (hI hi.1)).1
  have t2 : τm i' = 1 := (hE _ (hI hi.1)).2
  have r3 : ρm n' = 1 := (hE _ hn0).1
  have t3 : τm n' = 1 := (hE _ hn0).2
  have e0 : τm φ' * adg Z = adg Z * ρm φ' := by
    have a1 : τm g' = τm φ' := by rw [hgφ, map_mul, t1, mul_one]
    have a2 : ρm g' = ρm φ' := by rw [hgφ, map_mul, r1, mul_one]
    rw [← a1, ← a2]
    exact e
  have sc : SemiconjBy (adg Z) (ρm φ') (τm φ') := e0.symm
  have ep := sc.pow_right j
  let s' : ↥(Gal L) := ⟨φ ^ j * i * n0, (Gal L).mul_mem ((Gal L).mul_mem ((Gal L).pow_mem hφL j) hi.2) (hEL hn0)⟩
  have es : s' = φ' ^ j * i' * n' := Subtype.ext (by simp [s', φ', i', n'])
  have a1 : adg (ρ (φ ^ j * i * n0)) = ρm φ' ^ j := by
    have : ρm s' = ρm φ' ^ j := by rw [es, map_mul, map_mul, map_pow, r2, r3, mul_one, mul_one]
    exact this
  have a2 : adg (τ (φ ^ j * i * n0)) = τm φ' ^ j := by
    have : τm s' = τm φ' ^ j := by rw [es, map_mul, map_mul, map_pow, t2, t3, mul_one, mul_one]
    exact this
  rw [a1, a2]
  exact ep.symm

theorem aux (cheb : TotallyRealModularity.ChebotarevDegreeOne₂) (q : ℕ) (L E : Fld) (fL : FiniteDimensional ℚ L) (fE : FiniteDimensional ℚ E)
    (hLE : L ≤ E) (ρ τ : G → GL (Fin n) Kt) (hρ : IsHom (Gal L) ρ) (hτ : IsHom (Gal L) τ)
    (hE : ∀ g ∈ Gal E, adg (ρ g) = 1 ∧ adg (τ g) = 1) :
    ∃ T : Finset (Ideal Zb), (∀ P ∈ T, P.IsMaximal ∧ Dec P ≤ Gal L ∧
      ∃ Z : GL (Fin n) Kt, C.Fix q Z.val ∧ ∀ s ∈ Dec P, adg (τ s) * adg Z = adg Z * adg (ρ s)) ∧
      ∀ g ∈ S0 q (Gal L : Set G) ρ τ, ∃ P ∈ T, ∃ φ, IsFrob L P φ ∧ φ⁻¹ * g ∈ Gal E := by
  let res : G → (E →ₐ[ℚ] Qb) := fun g => (g : Qb →ₐ[ℚ] Qb).comp E.val
  have pick : ∀ f : E →ₐ[ℚ] Qb, ∃ P : Ideal Zb, (∃ g ∈ S0 q (Gal L : Set G) ρ τ, res g = f) →
      P.IsMaximal ∧ Dec P ≤ Gal L ∧
      (∃ Z : GL (Fin n) Kt, C.Fix q Z.val ∧ ∀ s ∈ Dec P, adg (τ s) * adg Z = adg Z * adg (ρ s)) ∧
      ∃ g ∈ S0 q (Gal L : Set G) ρ τ, res g = f ∧ ∃ φ, IsFrob L P φ ∧ φ⁻¹ * g ∈ Gal E := by
    intro f
    by_cases c : ∃ g ∈ S0 q (Gal L : Set G) ρ τ, res g = f
    · obtain ⟨g, hg, e⟩ := c
      obtain ⟨P, h1, h2, h3, h4⟩ := aux1 cheb q L E fL fE hLE ρ τ hρ hτ hE g hg
      exact ⟨P, fun _ => ⟨h1, h2, h3, g, hg, e, h4⟩⟩
    · exact ⟨⊥, fun h => absurd h c⟩
  choose Pf hPf using pick
  have : Fintype (E →ₐ[ℚ] Qb) := Fintype.ofFinite _
  refine ⟨(Finset.univ.filter fun f => ∃ g ∈ S0 q (Gal L : Set G) ρ τ, res g = f).image Pf, ?_, fun g hg => ?_⟩
  · intro P hP
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hP
    obtain ⟨a, b, c, -⟩ := hPf f (Finset.mem_filter.1 hf).2
    exact ⟨a, b, c⟩
  · obtain ⟨-, -, -, g', -, e, φ, hF, hφ⟩ := hPf (res g) ⟨g, hg, rfl⟩
    refine ⟨Pf (res g), Finset.mem_image.2 ⟨res g, Finset.mem_filter.2 ⟨Finset.mem_univ _, g, hg, rfl⟩, rfl⟩, φ, hF, ?_⟩
    have h1 : g'⁻¹ * g ∈ Gal E := by
      refine IntermediateField.mem_fixingSubgroup_iff _ _ |>.2 fun x hx => ?_
      have := DFunLike.congr_fun e ⟨x, hx⟩
      have h2 : g' x = g x := this
      show g'⁻¹ (g x) = x
      rw [← h2]
      exact g'.symm_apply_apply x
    have : φ⁻¹ * g = (φ⁻¹ * g') * (g'⁻¹ * g) := by group
    rw [this]
    exact (Gal E).mul_mem hφ h1
end DworkFamily.F.Fr
end
end
