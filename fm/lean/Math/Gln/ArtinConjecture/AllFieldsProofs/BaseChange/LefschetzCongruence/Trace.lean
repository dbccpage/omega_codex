import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinAllFieldsProofs.LefschetzTraceCongruence
open Submodule

variable {W : Type} [CommRing W] [IsDomain W] [IsPrincipalIdealRing W]
variable {M : Type} [AddCommGroup M] [Module W M]

def trR (g : M →ₗ[W] M) (p : Submodule W M) (hp : ∀ x ∈ p, g x ∈ p) : W :=
  LinearMap.trace W p (g.restrict hp)

theorem trace_restrict_congr (g : M →ₗ[W] M) {p p' : Submodule W M} (h : p = p') (hp : ∀ x ∈ p, g x ∈ p)
    (hp' : ∀ x ∈ p', g x ∈ p') : trR g p hp = trR g p' hp' := by subst h; rfl

variable [Module.Free W M] [Module.Finite W M]

theorem trace_eq_ker_add {N : Type} [AddCommGroup N] [Module W N] [Module.Free W N] [Module.Finite W N]
    (q : M →ₗ[W] N) (hq : Function.Surjective q) (g : M →ₗ[W] M) (gN : N →ₗ[W] N)
    (h : ∀ x, q (g x) = gN (q x)) (K : Submodule W M) (hK : LinearMap.ker q = K) (hg : ∀ x ∈ K, g x ∈ K) :
    LinearMap.trace W M g = trR g K hg + LinearMap.trace W N gN := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property q LinearMap.id hq
  have hqs : ∀ y, q (s y) = y := fun y => congrArg (fun f : N →ₗ[W] N => f y) hs
  have hr : ∀ x, x - s (q x) ∈ K := fun x => by rw [← hK]; simp [hqs]
  let r : M →ₗ[W] K := (LinearMap.id - s ∘ₗ q).codRestrict K hr
  have hsum : g = (g ∘ₗ K.subtype) ∘ₗ r + (g ∘ₗ s) ∘ₗ q := by
    ext x; simp [r]
  have h1 : r ∘ₗ (g ∘ₗ K.subtype) = g.restrict hg := by
    ext x
    have : q (g x.1) = 0 := LinearMap.mem_ker.1 ((SetLike.ext_iff.1 hK _).2 (hg x.1 x.2))
    simp [r, this]
  have h2 : q ∘ₗ (g ∘ₗ s) = gN := by
    ext y; simp [h, hqs]
  conv_lhs => rw [hsum]
  rw [map_add, LinearMap.trace_comp_comm' r (g ∘ₗ K.subtype), LinearMap.trace_comp_comm' q (g ∘ₗ s), h1, h2]
  rfl

theorem trace_ker_range {N : Type} [AddCommGroup N] [Module W N] [Module.Free W N] [Module.Finite W N]
    (f : M →ₗ[W] N) (g : M →ₗ[W] M) (gN : N →ₗ[W] N) (h : ∀ x, f (g x) = gN (f x))
    (hk : ∀ x ∈ LinearMap.ker f, g x ∈ LinearMap.ker f)
    (hr : ∀ y ∈ LinearMap.range f, gN y ∈ LinearMap.range f) :
    LinearMap.trace W M g = trR g (LinearMap.ker f) hk + trR gN (LinearMap.range f) hr :=
  trace_eq_ker_add f.rangeRestrict f.surjective_rangeRestrict g (gN.restrict hr)
    (fun x => Subtype.ext (by simpa using h x)) _ f.ker_rangeRestrict hk

theorem trace_restrict_eq_trace_of_smul_mem (g : M →ₗ[W] M) (p : Submodule W M) (hp : ∀ x ∈ p, g x ∈ p) {c : W} (hc0 : c ≠ 0)
    (hc : ∀ x, c • x ∈ p) : trR g p hp = LinearMap.trace W M g := by
  let ρ : M →ₗ[W] p := (c • LinearMap.id).codRestrict p (fun x => by simpa using hc x)
  have e1 : (p.subtype ∘ₗ g.restrict hp) ∘ₗ ρ = c • g := by
    ext x; simp [ρ]
  have e2 : ρ ∘ₗ (p.subtype ∘ₗ g.restrict hp) = c • g.restrict hp := by
    ext x; simp [ρ]
  have := LinearMap.trace_comp_comm' ρ (p.subtype ∘ₗ g.restrict hp)
  rw [e1, e2, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at this
  exact (mul_left_cancel₀ hc0 this).symm

theorem trace_restrict_comap_subtype (g : M →ₗ[W] M) (Z B : Submodule W M) (hBZ : B ≤ Z) (hZ : ∀ x ∈ Z, g x ∈ Z)
    (hB : ∀ x ∈ B, g x ∈ B) :
    trR (g.restrict hZ) (B.comap Z.subtype) (fun x hx => hB x.1 hx) = trR g B hB := by
  unfold trR
  rw [← LinearMap.trace_conj' ((g.restrict hZ).restrict (fun x hx => hB x.1 hx))
    (Submodule.comapSubtypeEquivOfLe hBZ)]
  congr 1

theorem trace_restrict_eq_of_le_of_smul_mem (g : M →ₗ[W] M) (S B : Submodule W M) (hBS : B ≤ S) (hS : ∀ x ∈ S, g x ∈ S)
    (hB : ∀ x ∈ B, g x ∈ B) {c : W} (hc0 : c ≠ 0) (hc : ∀ x ∈ S, c • x ∈ B) :
    trR g B hB = trR g S hS := by
  rw [← trace_restrict_comap_subtype g S B hBS hS hB]
  exact trace_restrict_eq_trace_of_smul_mem _ _ _ hc0 fun x => hc x.1 x.2

theorem dvd_trace {π : W} (hπ : π ≠ 0) (g : M →ₗ[W] M) {k e j : ℕ} (hj0 : 0 < j) (hj : k * e ≤ j)
    (h : ∀ x, ∃ y, (g ^ e) x = π ^ j • y) : π ^ k ∣ LinearMap.trace W M g := by
  rcases Nat.eq_zero_or_pos e with rfl | he
  · have hn : ∀ n x, ∃ y : M, x = π ^ n • y := by
      intro n
      induction n with
      | zero => exact fun x => ⟨x, by simp⟩
      | succ n ih =>
        intro x
        obtain ⟨y, hy⟩ := h x
        obtain ⟨z, hz⟩ := ih (π ^ (j - 1) • y)
        refine ⟨z, ?_⟩
        rw [pow_succ', mul_smul, ← hz, ← mul_smul, ← pow_succ', Nat.sub_add_cancel hj0]
        simpa using hy
    have hinj : Function.Injective (fun x : M => π ^ k • x) := smul_right_injective M (pow_ne_zero k hπ)
    choose T hT using fun x => hn k (g x)
    let S : M →ₗ[W] M :=
      { toFun := T
        map_add' := fun x y => hinj (by simp only [smul_add, ← hT, map_add])
        map_smul' := fun a x => hinj (by simp only [RingHom.id_apply, smul_comm (π ^ k) a, ← hT, map_smul]) }
    have : g = π ^ k • S := LinearMap.ext hT
    exact ⟨LinearMap.trace W M S, by rw [this, map_smul, smul_eq_mul]⟩
  · let N : Submodule W M := ⨆ i : Fin e, LinearMap.range (π ^ (k * (e - 1 - (i : ℕ))) • g ^ (i : ℕ))
    let L : M →ₗ[W] M := π ^ k • LinearMap.id
    have hL : Function.Injective L := fun a b hab => smul_right_injective M (pow_ne_zero k hπ) hab
    have hmem : ∀ (i : ℕ) (_ : i < e) (x : M), π ^ (k * (e - 1 - i)) • (g ^ i) x ∈ N := fun i hi x =>
      le_iSup (fun i : Fin e => LinearMap.range (π ^ (k * (e - 1 - (i : ℕ))) • g ^ (i : ℕ))) ⟨i, hi⟩ ⟨x, rfl⟩
    have hgN : N ≤ (N.map L).comap g := by
      refine iSup_le fun i => ?_
      rintro _ ⟨x, rfl⟩
      rw [Submodule.mem_comap, LinearMap.smul_apply, map_smul]
      have hs : g ((g ^ (i : ℕ)) x) = (g ^ ((i : ℕ) + 1)) x := by rw [pow_succ', Module.End.mul_apply]
      rw [hs]
      rcases Nat.lt_or_ge ((i : ℕ) + 1) e with hlt | hge
      · refine ⟨_, hmem _ hlt x, ?_⟩
        simp only [L, LinearMap.smul_apply, LinearMap.id_apply, smul_smul, ← pow_add]
        have : e - 1 - (i : ℕ) = (e - 1 - ((i : ℕ) + 1)) + 1 := by omega
        rw [this, Nat.mul_succ]; congr 2; omega
      · have hie : (i : ℕ) + 1 = e := by omega
        obtain ⟨y, hy⟩ := h x
        refine ⟨_, hmem 0 he (π ^ (j - k * e) • y), ?_⟩
        rw [hie, hy]
        simp only [L, LinearMap.smul_apply, LinearMap.id_apply, pow_zero, Module.End.one_apply, smul_smul,
          ← pow_add]
        congr 2
        have h1 : k * e = k * (e - 1) + k := by rw [← Nat.mul_succ]; congr 1; omega
        have h2 : e - 1 - (i : ℕ) = 0 := by omega
        simp only [h2, Nat.sub_zero, Nat.mul_zero]; omega
    have hgN' : ∀ x ∈ N, g x ∈ N.map L := fun x hx => hgN hx
    have hN : ∀ x ∈ N, g x ∈ N := fun x hx => by
      obtain ⟨y, hy, e'⟩ := hgN' x hx
      rw [← e']; exact N.smul_mem _ hy
    let E := Submodule.equivMapOfInjective L hL N
    let S : N →ₗ[W] N := E.symm.toLinearMap ∘ₗ g.restrict hgN'
    have hS : g.restrict hN = π ^ k • S := by
      ext x
      have := congrArg Subtype.val (E.apply_symm_apply (g.restrict hgN' x))
      rw [Submodule.coe_equivMapOfInjective_apply] at this
      exact this.symm
    have hc : ∀ x : M, π ^ (k * (e - 1)) • x ∈ N := fun x => by simpa using hmem 0 he x
    rw [← trace_restrict_eq_trace_of_smul_mem g N hN (pow_ne_zero _ hπ) hc, trR, hS, map_smul, smul_eq_mul]
    exact dvd_mul_right _ _

theorem trace_sub_free (g : M →ₗ[W] M) (B : Submodule W M) (hB : ∀ x ∈ B, g x ∈ B)
    [Module.Free W (M ⧸ B)] :
    LinearMap.trace W M g - trR g B hB = LinearMap.trace W (M ⧸ B) (B.mapQ B g hB) := by
  rw [trace_eq_ker_add B.mkQ (Submodule.mkQ_surjective B) g (B.mapQ B g hB) (fun x => rfl) B B.ker_mkQ hB]
  ring

theorem dvd_trace_sub {π : W} (hπ : π ≠ 0) (g : M →ₗ[W] M) (B : Submodule W M) (hB : ∀ x ∈ B, g x ∈ B)
    {k e j : ℕ} (hj0 : 0 < j) (hj : k * e ≤ j) (h : ∀ x, ∃ b ∈ B, ∃ y, (g ^ e) x = b + π ^ j • y) :
    π ^ k ∣ LinearMap.trace W M g - trR g B hB := by
  let T : Submodule W (M ⧸ B) := Submodule.torsion W (M ⧸ B)
  let gQ := B.mapQ B g hB
  have hT : ∀ x ∈ T, gQ x ∈ T := by
    rintro x ⟨a, ha⟩
    refine ⟨a, ?_⟩
    rw [Submonoid.smul_def] at ha ⊢
    rw [← map_smul, ha, map_zero]
  let gF := T.mapQ T gQ hT
  let q : M →ₗ[W] (M ⧸ B) ⧸ T := T.mkQ ∘ₗ B.mkQ
  have hq : Function.Surjective q := T.mkQ_surjective.comp B.mkQ_surjective
  have hcomm : ∀ x, q (g x) = gF (q x) := fun x => rfl
  have hker : ∀ x ∈ LinearMap.ker q, g x ∈ LinearMap.ker q := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    rw [hcomm, hx, map_zero]
  have hle : B ≤ LinearMap.ker q := fun x hx => by simp [q, (Submodule.Quotient.mk_eq_zero B).2 hx]
  have hann : ∀ s : Finset (M ⧸ B), (∀ x ∈ s, x ∈ T) → ∃ c : W, c ≠ 0 ∧ ∀ x ∈ s, c • x = 0 := by
    classical
    intro s
    induction s using Finset.induction with
    | empty => exact fun _ => ⟨1, one_ne_zero, by simp⟩
    | insert a s ha ih =>
      intro hs
      obtain ⟨c, hc0, hc⟩ := ih fun x hx => hs x (Finset.mem_insert_of_mem hx)
      obtain ⟨b, hb⟩ := hs a (Finset.mem_insert_self a s)
      rw [Submonoid.smul_def] at hb
      refine ⟨c * b, mul_ne_zero hc0 (nonZeroDivisors.coe_ne_zero b), fun x hx => ?_⟩
      rcases Finset.mem_insert.1 hx with rfl | hx
      · rw [mul_smul, hb, smul_zero]
      · rw [mul_comm, mul_smul, hc x hx, smul_zero]
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian T
  obtain ⟨c, hc0, hc⟩ := hann s fun x hx => hs ▸ Submodule.subset_span hx
  have hcT : ∀ x ∈ T, c • x = 0 := by
    intro x hx
    rw [← hs] at hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact hc x hx
    | zero => simp
    | add x y _ _ hx hy => rw [smul_add, hx, hy, add_zero]
    | smul a x _ hx => rw [smul_comm, hx, smul_zero]
  rw [trace_restrict_eq_of_le_of_smul_mem g (LinearMap.ker q) B hle hker hB hc0 (fun x hx => ?_),
    trace_eq_ker_add q hq g gF hcomm _ rfl hker, add_sub_cancel_left]
  · refine dvd_trace hπ gF hj0 hj fun y => ?_
    obtain ⟨x, rfl⟩ := hq y
    obtain ⟨b, hb, w, hw⟩ := h x
    refine ⟨q w, ?_⟩
    have : ∀ n, (gF ^ n) (q x) = q ((g ^ n) x) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih, hcomm]
    rw [this, hw, map_add, map_smul, LinearMap.mem_ker.1 (hle hb), zero_add]
  · have h1 : B.mkQ x ∈ T := by
      simpa [q, Submodule.Quotient.mk_eq_zero] using hx
    exact (Submodule.Quotient.mk_eq_zero B).1 (by simpa using hcT _ h1)

end ArtinAllFieldsProofs.LefschetzTraceCongruence
