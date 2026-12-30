import Gln.ArtinConjecture.AllFieldsProofs.EveryField.BasicModuleResolution.FreeCover
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.NeatLevelAdelicPowers
open CategoryTheory Topology Filter ArtinAllFields.EF.Sh

variable {R G : Type} [CommRing R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

section basic
variable (Hs : Subgroup G)

def gB : Set (G × Unit × R) := {b | b.1 ∈ (Hs : Set G) ∧ b.2.2 = 1}

abbrev basicG (F : Type) [AddCommGroup F] [Module R F] : Rep.{0} R G := (ind (gB (R := R) Hs)).obj (Rep.trivial R Unit F)

theorem isGraph_basicModule (o : IsOpen (Hs : Set G)) : IsGraph (gB (R := R) Hs) Hs (fun _ => ()) where
  isOpen := o
  mem b hb := ⟨hb.1, rfl, hb.2⟩
  gr l hl := ⟨hl, rfl⟩
  mul _ _ _ _ := rfl

theorem isSmoothAlong_triv (F : Type) [AddCommGroup F] [Module R F] : IsSmoothAlong Hs (fun _ => ()) (Rep.trivial R Unit F) :=
  fun _ => Eventually.of_forall fun _ _ => rfl

variable {Hs}

theorem basic_inv {F : Type} [AddCommGroup F] [Module R F] {f : G → F} (hf : f ∈ indSub (gB (R := R) Hs) (Rep.trivial R Unit F))
    {g h : G} (hh : h ∈ Hs) : f (g * h) = f g := by
  obtain ⟨a, -⟩ := hf
  simpa [Rep.trivial_ρ] using a (h, (), 1) ⟨hh, rfl⟩ g

theorem basic_free (o : IsOpen (Hs : Set G)) (ι : Type) : Module.Free R (basicG (R := R) Hs (ι →₀ R)) :=
  Module.Free.of_equiv ((isGraph_basicModule Hs o).sumEquiv _ (isSmoothAlong_triv Hs _)).symm

variable {P : Subgroup G} (I : Ideal R) (ι : Type)

def psiFun (f : G → (ι →₀ R)) (g : G) : P ⧸ Hs.subgroupOf P → (ι →₀ R ⧸ I) :=
  fun x => Finsupp.mapRange (Ideal.Quotient.mk I) (map_zero _) (f (g * x.out))

variable {I ι}

theorem psiFun_finite (o : IsOpen (Hs : Set G)) {f : G → (ι →₀ R)} (hf : f ∈ indSub (gB (R := R) Hs) (Rep.trivial R Unit (ι →₀ R)))
    (g : G) : (Function.support (psiFun (Hs := Hs) (P := P) I ι f g)).Finite := by
  have B := (isGraph_basicModule Hs o).finite_supp hf
  let m : P ⧸ Hs.subgroupOf P → G ⧸ Hs := fun x => ((g * x.out : G) : G ⧸ Hs)
  refine (Set.Finite.preimage (f := m) (fun x _ y _ e => ?_) B).subset fun x hx => ?_
  · have e' := QuotientGroup.eq.1 e
    rw [← QuotientGroup.out_eq' x, ← QuotientGroup.out_eq' y, QuotientGroup.eq, Subgroup.mem_subgroupOf]
    simpa [mul_assoc] using e'
  · change f ((m x).out) ≠ 0
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul Hs (g * x.out)
    rw [hk, basic_inv hf k.2]
    intro z
    exact hx (by simp [psiFun, z])

variable (Hs) in
def psi (o : IsOpen (Hs : Set G)) (f : indSub (gB (R := R) Hs) (Rep.trivial R Unit (ι →₀ R))) (g : G) :
    P ⧸ Hs.subgroupOf P →₀ (ι →₀ R ⧸ I) :=
  Finsupp.ofSupportFinite _ (psiFun_finite o f.2 g)

theorem psi_apply (o : IsOpen (Hs : Set G)) (f : indSub (gB (R := R) Hs) (Rep.trivial R Unit (ι →₀ R))) (g : G)
    (x : P ⧸ Hs.subgroupOf P) :
    psi Hs o f g x = Finsupp.mapRange (Ideal.Quotient.mk I) (map_zero _) (f.1 (g * x.out)) := by
  simp [psi, Finsupp.ofSupportFinite_coe, psiFun]

theorem psi_mem (o : IsOpen (Hs : Set G)) (oP : IsOpen (P : Set G)) (le : Hs ≤ P)
    (f : indSub (gB (R := R) Hs) (Rep.trivial R Unit (ι →₀ R))) :
    psi Hs o f ∈ indSub (gP (R := R) P) (freeCoverRep I Hs ι) := by
  refine (isGraph_of_isOpen_subgroup P oP).mem_iff.2 ⟨fun l hl g => ?_, ?_, ?_⟩
  · rw [φP_of P hl]
    change Finsupp.mapDomain (fun x => (⟨l, hl⟩ : P) • x) (psi Hs o f (g * l)) = psi Hs o f g
    set l' : P := ⟨l, hl⟩
    ext x : 1
    rw [show x = l' • (l'⁻¹ • x) by simp, Finsupp.mapDomain_apply_of_injective (MulAction.injective l'), psi_apply, psi_apply,
      smul_inv_smul]
    congr 1
    set y := l'⁻¹ • x
    have hy : ((l' * y.out : P) : P ⧸ Hs.subgroupOf P) = x := by
      have : ((l' * y.out : P) : P ⧸ Hs.subgroupOf P) = l' • y := by
        conv_rhs => rw [← QuotientGroup.out_eq' y]
        rfl
      rw [this, smul_inv_smul]
    have k : (x.out)⁻¹ * (l' * y.out) ∈ Hs.subgroupOf P := QuotientGroup.eq.1 (by rw [QuotientGroup.out_eq', hy])
    rw [Subgroup.mem_subgroupOf] at k
    have e : g * l * ((y.out : P) : G) = g * (x.out : P) * (((x.out)⁻¹ * (l' * y.out) : P) : G) := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, l']
      group
    rw [e, basic_inv f.2 k]
  · obtain ⟨-, c, -⟩ := f.2
    filter_upwards [c] with y hy g
    ext x : 1
    rw [psi_apply, psi_apply, mul_assoc, hy]
  · obtain ⟨-, -, C, k, e⟩ := f.2
    refine ⟨C, k, fun g hg => ?_⟩
    ext x : 1
    rw [psi_apply]
    have : f.1 (g * x.out) = 0 := e _ fun b hb => by
      rw [mul_assoc]; exact hg _ (P.mul_mem (x.out).2 (le hb.1))
    simp [this]

variable (I ι) in
def psiHom (o : IsOpen (Hs : Set G)) (oP : IsOpen (P : Set G)) (le : Hs ≤ P) :
    basicG (R := R) Hs (ι →₀ R) ⟶ indP P (freeCoverRep I Hs ι) :=
  mkHom
    { toFun := fun f => ⟨psi Hs o f, psi_mem o oP le f⟩
      map_add' := fun f f' => by
        refine Subtype.ext (funext fun g => ?_)
        ext x : 1
        simp only [psi_apply]
        ext i
        simp [psi_apply]
      map_smul' := fun r f => by
        refine Subtype.ext (funext fun g => ?_)
        ext x : 1
        simp only [psi_apply]
        ext i
        simp [Algebra.smul_def, psi_apply] }
    fun a f => by
      refine Subtype.ext (funext fun g => ?_)
      ext x : 1
      change psi Hs o _ g x = psi Hs o f (a⁻¹ * g) x
      rw [psi_apply, psi_apply, mul_assoc]
      rfl

theorem psiHom_apply (o : IsOpen (Hs : Set G)) (oP : IsOpen (P : Set G)) (le : Hs ≤ P)
    (f : basicG (R := R) Hs (ι →₀ R)) (g : G) (x : P ⧸ Hs.subgroupOf P) :
    ((psiHom I ι o oP le).hom f).1 g x = Finsupp.mapRange (Ideal.Quotient.mk I) (map_zero _) (f.1 (g * x.out)) :=
  psi_apply o f g x

variable (I) in
def liftQ (r : R ⧸ I) : R := if r = 0 then 0 else Function.surjInv Ideal.Quotient.mk_surjective r

theorem mk_liftQ (r : R ⧸ I) : Ideal.Quotient.mk I (liftQ I r) = r := by
  unfold liftQ; split_ifs with h
  · simp [h]
  · exact Function.surjInv_eq _ r

theorem liftQ_zero : liftQ I 0 = 0 := by simp [liftQ]

variable (I ι) in
def finsuppQuotientLift (c : ι →₀ R ⧸ I) : ι →₀ R := Finsupp.mapRange (liftQ I) liftQ_zero c

theorem mk_finsuppQuotientLift (c : ι →₀ R ⧸ I) : Finsupp.mapRange (Ideal.Quotient.mk I) (map_zero _) (finsuppQuotientLift I ι c) = c := by
  ext i; simp [finsuppQuotientLift, mk_liftQ]

theorem ne_zero_of_finsuppQuotientLift_ne_zero {c : ι →₀ R ⧸ I} (h : finsuppQuotientLift I ι c ≠ 0) : c ≠ 0 := fun e => h (by simp [finsuppQuotientLift, e])

theorem psiHom_surjective (o : IsOpen (Hs : Set G)) (oP : IsOpen (P : Set G)) (le : Hs ≤ P) (nrm : Nrm P Hs) :
    Function.Surjective (psiHom I ι o oP le).hom := by
  intro φ
  have hG := isGraph_of_isOpen_subgroup (R := R) P oP
  obtain ⟨eqv, c, C, k, e⟩ := hG.mem_iff.1 φ.2
  have inv : ∀ g, ∀ h ∈ Hs, φ.1 (g * h) = φ.1 g := fun g h hh => by
    rw [hG.equivariant φ.2 (le hh), φP_of P (le hh)]
    have : (⟨h, le hh⟩ : P)⁻¹ = ⟨h⁻¹, le (Hs.inv_mem hh)⟩ := rfl
    rw [this, covRep_triv nrm (Hs.inv_mem hh)]; rfl
  let f : G → ι →₀ R := fun g => finsuppQuotientLift I ι (φ.1 g o₁)
  obtain ⟨s, hs, hs'⟩ := c.exists_mem
  have cov : C ⊆ ⋃ c' : C, (fun z => z * (c' : G)⁻¹) ⁻¹' interior s := fun z hz =>
    Set.mem_iUnion.2 ⟨⟨z, hz⟩, by simpa using mem_interior_iff_mem_nhds.2 hs⟩
  obtain ⟨t, ht⟩ := k.elim_finite_subcover _ (fun c' => isOpen_interior.preimage (continuous_mul_const _)) cov
  let M : Finset G := t.biUnion fun c' => (φ.1 c').support.image fun x => ((x.out : P) : G)
  have mem : f ∈ indSub (gB (R := R) Hs) (Rep.trivial R Unit (ι →₀ R)) := by
    refine (isGraph_basicModule Hs o).mem_iff.2 ⟨fun l hl g => ?_, ?_, ?_⟩
    · simp only [Rep.trivial_ρ, LinearMap.id_apply, f, inv g l hl]
      rfl
    · filter_upwards [c] with y hy g
      simp only [f, hy]
    · refine ⟨(fun q : G × G => q.1 * q.2) '' (C ×ˢ (M : Set G)), (k.prod M.finite_toSet.isCompact).image continuous_mul,
        fun g hg => ?_⟩
      by_contra hf
      have h1 : φ.1 g o₁ ≠ 0 := ne_zero_of_finsuppQuotientLift_ne_zero hf
      have h2 : φ.1 g ≠ 0 := fun z => h1 (by simp [z])
      obtain ⟨l, hl, hlC⟩ : ∃ l ∈ P, g * l ∈ C := by
        by_contra hn; push Not at hn; exact h2 (e g hn)
      obtain ⟨c', hc't, hc'⟩ := Set.mem_iUnion₂.1 (ht hlC)
      have eqc : φ.1 (g * l) = φ.1 c' := by
        have := hs' _ (interior_subset hc') (c' : G)
        simpa using this
      set l' : P := ⟨l, hl⟩
      have ev : φ.1 (g * l) (l'⁻¹ • o₁) = φ.1 g o₁ := by
        rw [hG.equivariant φ.2 hl, φP_of P hl]
        change Finsupp.mapDomain (fun x => l'⁻¹ • x) (φ.1 g) (l'⁻¹ • o₁) = _
        rw [Finsupp.mapDomain_apply_of_injective (MulAction.injective l'⁻¹)]
      have mM : (((l'⁻¹ • o₁ (P := P) (H := Hs)).out : P) : G) ∈ M := by
        refine Finset.mem_biUnion.2 ⟨c', hc't, Finset.mem_image.2 ⟨_, ?_, rfl⟩⟩
        rw [Finsupp.mem_support_iff, ← eqc, ev]; exact h1
      set m : P := (l'⁻¹ • o₁ (P := P) (H := Hs)).out
      have hm : m⁻¹ * l'⁻¹ ∈ Hs.subgroupOf P := by
        refine QuotientGroup.eq.1 ?_
        rw [QuotientGroup.out_eq']
        change ((l'⁻¹ * 1 : P) : P ⧸ Hs.subgroupOf P) = _
        rw [mul_one]
      rw [Subgroup.mem_subgroupOf] at hm
      refine hg (l * m) ?_ ⟨(g * l, m), ⟨hlC, mM⟩, by simp [mul_assoc]⟩
      have := Hs.inv_mem hm
      simpa using this
  refine ⟨⟨f, mem⟩, Subtype.ext (funext fun g => ?_)⟩
  ext x : 1
  rw [psiHom_apply]
  change Finsupp.mapRange _ _ (finsuppQuotientLift I ι (φ.1 (g * x.out) o₁)) = _
  rw [mk_finsuppQuotientLift, hG.equivariant φ.2 (x.out).2, φP_of P (x.out).2]
  change Finsupp.mapDomain (fun y => (x.out)⁻¹ • y) (φ.1 g) o₁ = _
  have key : ∀ y : P, y⁻¹ • ((y : P) : P ⧸ Hs.subgroupOf P) = o₁ := fun y => by
    change ((y⁻¹ * y : P) : P ⧸ Hs.subgroupOf P) = _
    rw [inv_mul_cancel]
  have : o₁ (P := P) (H := Hs) = (x.out)⁻¹ • x := by
    rw [← key x.out, QuotientGroup.out_eq']
  rw [this, Finsupp.mapDomain_apply_of_injective (MulAction.injective _)]

def ringDivByNat (p : ℕ) (r : R) : R :=
  if h : r ∈ Ideal.span {(p : R)} ∧ r ≠ 0 then Classical.choose (Ideal.mem_span_singleton'.1 h.1) else 0

theorem ringDivByNat_zero (p : ℕ) : ringDivByNat (R := R) p 0 = 0 := by simp [ringDivByNat]

theorem natCast_mul_ringDivByNat (p : ℕ) {r : R} (h : r ∈ Ideal.span {(p : R)}) : (p : R) * ringDivByNat p r = r := by
  unfold ringDivByNat
  split_ifs with h'
  · rw [mul_comm]; exact Classical.choose_spec (Ideal.mem_span_singleton'.1 h'.1)
  · push Not at h'; simp [h' h]

theorem psiHom_exact (p : ℕ) (o : IsOpen (Hs : Set G)) (oP : IsOpen (P : Set G)) (le : Hs ≤ P) :
    Function.Exact (fun v : basicG (R := R) Hs (ι →₀ R) => p • v) (psiHom (Ideal.span {(p : R)}) ι o oP le).hom := by
  intro f
  constructor
  · intro hf
    have h0 : ∀ g i, f.1 g i ∈ Ideal.span {(p : R)} := fun g i => by
      have := congrArg (fun φ : indP P (freeCoverRep (Ideal.span {(p : R)}) Hs ι) => φ.1 g o₁ i) hf
      erw [psiHom_apply] at this
      have hm : (((o₁ (P := P) (H := Hs)).out : P) : G) ∈ Hs := by
        have := QuotientGroup.out_eq' (o₁ (P := P) (H := Hs))
        rw [QuotientGroup.eq] at this
        simpa [Subgroup.mem_subgroupOf] using this
      rw [basic_inv f.2 hm] at this
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      simpa using this
    let f' : G → ι →₀ R := fun g => Finsupp.mapRange (ringDivByNat p) (ringDivByNat_zero p) (f.1 g)
    have mem : f' ∈ indSub (gB (R := R) Hs) (Rep.trivial R Unit (ι →₀ R)) := by
      obtain ⟨a, c, C, k, e⟩ := f.2
      refine ⟨fun b hb g => ?_, c.mono fun x hx g => by simp only [f', hx], C, k, fun g hg => by simp [f', e g hg]⟩
      have := a b hb g
      rw [hb.2, one_smul] at this
      change f.1 (g * b.1) = f.1 g at this
      change b.2.2 • f' (g * b.1) = f' g
      rw [hb.2, one_smul]
      simp only [f', this]
    refine ⟨⟨f', mem⟩, Subtype.ext (funext fun g => ?_)⟩
    ext i
    change (p • f' g) i = f.1 g i
    simp [f', nsmul_eq_mul, natCast_mul_ringDivByNat p (h0 g i)]
  · rintro ⟨v, rfl⟩
    refine Subtype.ext (funext fun g => ?_)
    ext x i
    change ((psiHom (Ideal.span {(p : R)}) ι o oP le).hom (p • v)).1 g x i = 0
    rw [psiHom_apply]
    change Ideal.Quotient.mk _ ((p • v.1 (g * x.out)) i) = 0
    rw [Finsupp.smul_apply, nsmul_eq_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

end basic
end ArtinAllFieldsProofs.NeatLevelAdelicPowers
