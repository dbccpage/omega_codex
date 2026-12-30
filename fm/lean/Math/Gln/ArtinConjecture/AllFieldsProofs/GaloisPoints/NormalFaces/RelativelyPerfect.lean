import Mathlib
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.CohenStructure
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.YNice
open IsLocalRing TensorProduct

def Fr (_p : ℕ) (A : Type) : Type := A

section
variable (p : ℕ) {A : Type} [CommRing A]
instance : AddCommGroup (Fr p A) := inferInstanceAs (AddCommGroup A)
def toFr : A ≃+ Fr p A := AddEquiv.refl A
variable [Fact p.Prime] [CharP A p]
instance : Module A (Fr p A) := Module.compHom A (frobenius A p)
@[simp] theorem smul_toFr (x m : A) : x • toFr p m = toFr p (x ^ p * m) := rfl
theorem finite_Fr (h : (frobenius A p).Finite) : Module.Finite A (Fr p A) := h

def mulFr (g : A) : Fr p A →ₗ[A] Fr p A where
  toFun m := toFr p (g * (toFr p).symm m)
  map_add' x y := by simp [mul_add]
  map_smul' x y := by
    obtain ⟨y, rfl⟩ := (toFr p).surjective y
    simp [mul_left_comm]

@[simp] theorem mulFr_apply (g m : A) : mulFr p g (toFr p m) = toFr p (g * m) := rfl

variable {B : Type} [CommRing B] [CharP B p] [Algebra A B]
instance (priority := 50) : Module A (Fr p B) := Module.compHom (Fr p B) (algebraMap A B)
instance : IsScalarTower A B (Fr p B) := ⟨fun a b x => by
  rw [Algebra.smul_def, mul_smul]; rfl⟩

def relMap : Fr p A →ₗ[A] Fr p B where
  toFun m := toFr p (algebraMap A B ((toFr p).symm m))
  map_add' x y := by simp
  map_smul' x y := by
    obtain ⟨y, rfl⟩ := (toFr p).surjective y
    simp only [smul_toFr, AddEquiv.symm_apply_apply, map_mul, map_pow]
    rfl

def relPhi : B ⊗[A] Fr p A →ₗ[B] Fr p B := (relMap p).liftBaseChange B

@[simp] theorem relPhi_tmul (w : B) (m : A) :
    relPhi p (w ⊗ₜ[A] toFr p m) = toFr p (w ^ p * algebraMap A B m) := rfl

def mu (g : A) : B ⊗[A] Fr p A →ₗ[B] B ⊗[A] Fr p A := (mulFr p g).baseChange B

@[simp] theorem mu_tmul (g : A) (w : B) (m : A) : mu p g (w ⊗ₜ[A] toFr p m) = w ⊗ₜ[A] toFr p (g * m) := rfl

theorem mu_mul (f g : A) (τ : B ⊗[A] Fr p A) : mu p f (mu p g τ) = mu p (f * g) τ := by
  induction τ using TensorProduct.induction_on with
  | zero => simp
  | tmul w m => obtain ⟨m, rfl⟩ := (toFr p).surjective m; simp [mul_assoc]
  | add x y hx hy => simp [hx, hy]

theorem mu_add (f g : A) (τ : B ⊗[A] Fr p A) : mu p (f + g) τ = mu p f τ + mu p g τ := by
  induction τ using TensorProduct.induction_on with
  | zero => simp
  | tmul w m => obtain ⟨m, rfl⟩ := (toFr p).surjective m; simp [add_mul, tmul_add]
  | add x y hx hy => simp only [map_add, hx, hy]; abel

theorem mu_one (τ : B ⊗[A] Fr p A) : mu p 1 τ = τ := by
  induction τ using TensorProduct.induction_on with
  | zero => simp
  | tmul w m => obtain ⟨m, rfl⟩ := (toFr p).surjective m; simp
  | add x y hx hy => simp [hx, hy]

theorem mu_zero (τ : B ⊗[A] Fr p A) : mu p 0 τ = 0 := by
  simpa using (mu_add p 0 0 τ)

theorem mu_pow (x : A) (τ : B ⊗[A] Fr p A) : mu p (x ^ p) τ = algebraMap A B x • τ := by
  induction τ using TensorProduct.induction_on with
  | zero => simp
  | tmul w m =>
    obtain ⟨m, rfl⟩ := (toFr p).surjective m
    rw [mu_tmul, ← smul_toFr, ← smul_tmul, TensorProduct.smul_tmul', Algebra.smul_def, smul_eq_mul]
  | add x y hx hy => simp [hx, hy]

theorem relPhi_mu (g : A) (τ : B ⊗[A] Fr p A) :
    (toFr p).symm (relPhi p (mu p g τ)) = algebraMap A B g * (toFr p).symm (relPhi p τ) := by
  induction τ using TensorProduct.induction_on with
  | zero => simp
  | tmul w m => obtain ⟨m, rfl⟩ := (toFr p).surjective m; simp [mul_left_comm]
  | add x y hx hy => simp [hx, hy, mul_add]

theorem smul_toFr' (x : B) (m : Fr p B) : (toFr p).symm (x • m) = x ^ p * (toFr p).symm m := rfl

end

section
variable (p : ℕ) [Fact p.Prime] {A B : Type} [CommRing A] [CommRing B] [CharP A p] [CharP B p] [Algebra A B]
  [IsNoetherianRing A] [IsNoetherianRing B] [IsLocalRing A] [IsLocalRing B]
  (hm : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B)

include hm

theorem relPhi_surjective [CharP (ResidueField B) p] (hkB : Function.Surjective (frobenius (ResidueField B) p)) (hB : (frobenius B p).Finite) :
    Function.Surjective (relPhi p (A := A) (B := B)) := by
  have := finite_Fr p hB
  rw [← LinearMap.range_eq_top]
  set N := LinearMap.range (relPhi p (A := A) (B := B)) with hN
  let Nr : AddSubgroup B := N.toAddSubgroup.map (toFr p).symm.toAddMonoidHom
  have hNr : ∀ x : B, x ∈ Nr ↔ toFr p x ∈ N := fun x =>
    ⟨fun ⟨y, hy, e⟩ => by rw [← e]; simpa using hy, fun hx => ⟨_, hx, by simp⟩⟩
  have hmul : ∀ (g : A) (x : B), x ∈ Nr → algebraMap A B g * x ∈ Nr := fun g x hx => by
    obtain ⟨τ, hτ⟩ := (hNr x).1 hx
    refine (hNr _).2 ⟨mu p g τ, (toFr p).symm.injective ?_⟩
    rw [relPhi_mu, hτ]; simp
  have step : ∀ x : B, ∃ n ∈ Nr, x - n ∈ maximalIdeal B := fun x => by
    obtain ⟨y, hy⟩ := hkB (residue B x)
    obtain ⟨v, rfl⟩ := residue_surjective y
    refine ⟨v ^ p, (hNr _).2 ⟨v ⊗ₜ toFr p 1, by simp⟩, ?_⟩
    rw [← residue_eq_zero_iff, map_sub, ← hy, frobenius_def, map_pow, sub_self]
  have lift : ∀ (k : ℕ), ∀ z ∈ maximalIdeal B ^ k, ∀ c : B, ∃ n ∈ Nr, c * z - n ∈ maximalIdeal B ^ (k + 1) := by
    intro k z hz
    replace hz : z ∈ Submodule.span B (algebraMap A B '' (maximalIdeal A ^ k : Ideal A)) := by
      rw [← hm, ← Ideal.map_pow] at hz; exact hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨g, hg, rfl⟩ := hz
      intro c
      obtain ⟨n₀, hn₀, hc⟩ := step c
      refine ⟨algebraMap A B g * n₀, hmul g _ hn₀, ?_⟩
      rw [mul_comm c, ← mul_sub, pow_succ]
      refine Ideal.mul_mem_mul ?_ hc
      rw [← hm, ← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ hg
    | zero => exact fun c => ⟨0, zero_mem _, by simp⟩
    | add a b _ _ ha hb =>
      intro c
      obtain ⟨u, hu, hu'⟩ := ha c
      obtain ⟨v, hv, hv'⟩ := hb c
      exact ⟨u + v, add_mem hu hv, by rw [mul_add, add_sub_add_comm]; exact add_mem hu' hv'⟩
    | smul d z _ ha =>
      intro c
      obtain ⟨u, hu, hu'⟩ := ha (c * d)
      exact ⟨u, hu, by rwa [smul_eq_mul, ← mul_assoc]⟩
  have steps : ∀ (k : ℕ) (x : B), ∃ n ∈ Nr, x - n ∈ maximalIdeal B ^ k := fun k => by
    induction k with
    | zero => exact fun x => ⟨0, zero_mem _, by simp⟩
    | succ k ih =>
      intro x
      obtain ⟨n, hn, hx⟩ := ih x
      obtain ⟨n', hn', hz⟩ := lift k _ hx 1
      exact ⟨n + n', add_mem hn hn', by rwa [← sub_sub, ← one_mul (x - n)]⟩
  have hI : maximalIdeal B ≤ (Ideal.span ((fun x : B => x ^ p) '' maximalIdeal B)).radical := fun x hx =>
    ⟨p, Ideal.subset_span ⟨x, hx, rfl⟩⟩
  obtain ⟨k, hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hI (IsNoetherian.noetherian _)
  refine top_le_iff.1 (Submodule.le_of_le_smul_of_le_jacobson_bot (I := maximalIdeal B) Module.Finite.fg_top
    (IsLocalRing.maximalIdeal_le_jacobson _) fun m _ => ?_)
  obtain ⟨x, rfl⟩ := (toFr p).surjective m
  obtain ⟨n, hn, hx⟩ := steps k x
  have hx : toFr p (x - n) ∈ maximalIdeal B • (⊤ : Submodule B (Fr p B)) := by
    have := hk hx
    generalize x - n = d at this ⊢
    induction this using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨y, hy, rfl⟩ := hz
      have := Submodule.smul_mem_smul hy (Submodule.mem_top (x := toFr p (1 : B)) (R := B))
      rwa [smul_toFr, mul_one] at this
    | zero => simp
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul c z _ ha =>
      have : toFr p (c • z) = mulFr p c (toFr p z) := rfl
      rw [this]
      exact (Submodule.smul_le (P := (maximalIdeal B • (⊤ : Submodule B (Fr p B))).comap (mulFr p c))).2 (fun r hr y _ => by
        rw [Submodule.mem_comap, map_smul]; exact Submodule.smul_mem_smul hr Submodule.mem_top) ha
  exact Submodule.mem_sup.2 ⟨_, (hNr n).1 hn, _, hx, by simp⟩

variable [Module.Flat A B]

theorem relPhi_injective [CharP (ResidueField A) p] (hkA : Function.Surjective (frobenius (ResidueField A) p))
    (hA : (frobenius A p).Finite) (hs : Function.Surjective (relPhi p (A := A) (B := B))) :
    Function.Injective (relPhi p (A := A) (B := B)) := by
  classical
  have := finite_Fr p hA
  obtain ⟨v, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian (maximalIdeal A))
  let L : (Fin v → B ⊗[A] Fr p A) →ₗ[B] B ⊗[A] Fr p A := ∑ l, (mu p (g l)).comp (LinearMap.proj l)
  have hL : ∀ x, L x = ∑ l, mu p (g l) (x l) := fun x => by simp [L]
  let M := LinearMap.range L
  have hmu : ∀ f ∈ maximalIdeal A, ∀ x, mu p f x ∈ M := fun f hf x => by
    rw [← hg] at hf
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun A).1 hf
    refine ⟨fun l => mu p (a l) x, ?_⟩
    rw [hL]
    simp only [mu_mul, smul_eq_mul]
    generalize (Finset.univ : Finset (Fin v)) = s
    induction s using Finset.induction_on with
    | empty => simp [mu_zero]
    | insert l s hl ih => rw [Finset.sum_insert hl, Finset.sum_insert hl, mu_add, ih, mul_comm (a l)]
  have base : ∀ τ : B ⊗[A] Fr p A, ∃ u : B, τ - u ⊗ₜ toFr p (1 : A) ∈ M := fun τ => by
    induction τ using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul w m =>
      obtain ⟨m, rfl⟩ := (toFr p).surjective m
      obtain ⟨y, hy⟩ := hkA (residue A m)
      obtain ⟨c, rfl⟩ := residue_surjective y
      refine ⟨algebraMap A B c * w, ?_⟩
      have hd : m - c ^ p ∈ maximalIdeal A := by
        rw [← residue_eq_zero_iff, map_sub, ← hy, frobenius_def, map_pow, sub_self]
      convert hmu _ hd (w ⊗ₜ toFr p (1 : A)) using 1
      rw [mu_tmul, mul_one, map_sub, tmul_sub, ← mul_one (c ^ p), ← smul_toFr, ← smul_tmul, Algebra.smul_def]
    | add x y hx hy =>
      obtain ⟨u, hu⟩ := hx; obtain ⟨w, hw⟩ := hy
      exact ⟨u + w, by rw [add_tmul, add_sub_add_comm]; exact add_mem hu hw⟩
  set K := LinearMap.ker (relPhi p (A := A) (B := B)) with hK
  have hKmu : ∀ (f : A), ∀ τ ∈ K, mu p f τ ∈ K := fun f τ hτ => by
    rw [hK, LinearMap.mem_ker] at hτ ⊢
    exact (toFr p).symm.injective (by rw [relPhi_mu, hτ]; simp)
  have hKM : ∀ τ ∈ K, τ ∈ M := fun τ hτ => by
    obtain ⟨u, x, hx⟩ := base τ
    have hu : u ^ p ∈ maximalIdeal B := by
      have h1 := congrArg (fun z => (toFr p).symm (relPhi p z)) hx
      simp only [map_sub, relPhi_tmul, LinearMap.mem_ker.1 hτ, map_zero, map_neg, AddEquiv.symm_apply_apply, map_one,
        mul_one, zero_sub] at h1
      rw [← neg_mem_iff, ← h1, hL, map_sum, map_sum]
      refine sum_mem fun l _ => ?_
      rw [relPhi_mu]
      refine Ideal.mul_mem_right _ _ (hm ▸ Ideal.mem_map_of_mem _ ?_)
      rw [← hg]; exact Submodule.subset_span ⟨l, rfl⟩
    replace hu : u ∈ Submodule.span B (algebraMap A B '' (maximalIdeal A : Ideal A)) := by
      have := Ideal.IsPrime.mem_of_pow_mem inferInstance _ hu
      rw [← hm] at this; exact this
    have hu1 : ∀ w : B, (w * u) ⊗ₜ toFr p (1 : A) ∈ M := by
      clear hx
      induction hu using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨f, hf, rfl⟩ := hz
        intro w
        rw [mul_comm, ← Algebra.smul_def, smul_tmul, smul_toFr]
        exact hmu _ (Ideal.pow_mem_of_mem _ hf _ (Fact.out : p.Prime).pos) (w ⊗ₜ toFr p (1 : A))
      | zero => simp
      | add a b _ _ ha hb => exact fun w => by rw [mul_add, add_tmul]; exact add_mem (ha w) (hb w)
      | smul c z _ ha => exact fun w => by rw [smul_eq_mul, ← mul_assoc]; exact ha _
    have := hu1 1
    rw [one_mul] at this
    have e : τ = L x + u ⊗ₜ toFr p (1 : A) := by rw [hx]; abel
    rw [e]; exact add_mem ⟨x, rfl⟩ this
  have hKK : K ≤ ⨆ f ∈ maximalIdeal A, K.map (mu p f) := fun τ hτ => by
    obtain ⟨x, hx⟩ := hKM τ hτ
    let φ := fun l => (toFr p).symm (relPhi p (x l))
    have h0 : ∑ l, g l • φ l = 0 := by
      have h1 := congrArg (toFr p).symm (LinearMap.mem_ker.1 hτ)
      rw [← hx, hL, map_sum, map_sum, map_zero] at h1
      simp only [relPhi_mu] at h1
      simpa [φ, Algebra.smul_def] using h1
    obtain ⟨k, a, y, hy, ha⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (R := A) (M := B) h0
    choose u hu using fun j => hs (toFr p (y j))
    let x' := fun l => x l - ∑ j, mu p (a l j) (u j)
    have hx' : ∀ l, x' l ∈ K := fun l => by
      rw [hK, LinearMap.mem_ker]
      apply (toFr p).symm.injective
      simp only [x', map_sub, map_sum, relPhi_mu, hu, AddEquiv.symm_apply_apply, map_zero]
      have := hy l
      simp only [φ, Algebra.smul_def] at this
      rw [this, sub_self]
    have e : τ = ∑ l, mu p (g l) (x' l) := by
      simp only [x', map_sub, map_sum, mu_mul, Finset.sum_sub_distrib]
      rw [← hL, hx, Finset.sum_comm, Finset.sum_eq_zero, sub_zero]
      intro j _
      have hsum : ∀ s : Finset (Fin v), ∑ l ∈ s, mu p (g l * a l j) (u j) = mu p (∑ l ∈ s, g l * a l j) (u j) := fun s => by
        induction s using Finset.induction_on with
        | empty => simp [mu_zero]
        | insert l s hl ih => rw [Finset.sum_insert hl, Finset.sum_insert hl, mu_add, ih]
      rw [hsum, ha j, mu_zero]
    rw [e]
    exact sum_mem fun l _ => Submodule.mem_iSup_of_mem (g l) (Submodule.mem_iSup_of_mem
      (by rw [← hg]; exact Submodule.subset_span ⟨l, rfl⟩) (Submodule.mem_map_of_mem (hx' l)))
  have hKk : ∀ k, K ≤ ⨆ f ∈ maximalIdeal A ^ k, K.map (mu p f) := fun k => by
    induction k with
    | zero => exact fun τ hτ => Submodule.mem_iSup_of_mem 1 (Submodule.mem_iSup_of_mem (by simp) ⟨τ, hτ, mu_one p τ⟩)
    | succ k ih =>
      refine hKK.trans (iSup₂_le fun f hf => (Submodule.map_mono ih).trans ?_)
      simp only [Submodule.map_iSup]
      refine iSup₂_le fun f' hf' => ?_
      rintro _ ⟨_, ⟨τ, hτ, rfl⟩, rfl⟩
      exact Submodule.mem_iSup_of_mem (f * f') (Submodule.mem_iSup_of_mem
        (by rw [pow_succ']; exact Ideal.mul_mem_mul hf hf') ⟨τ, hτ, (mu_mul p f f' τ).symm⟩)
  have hI : maximalIdeal A ≤ ((maximalIdeal A).map (frobenius A p)).radical := fun x hx =>
    ⟨p, Ideal.mem_map_of_mem (frobenius A p) hx⟩
  obtain ⟨k, hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hI (IsNoetherian.noetherian _)
  rw [← LinearMap.ker_eq_bot]
  refine Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal B) K (IsNoetherian.noetherian _) ?_
    (IsLocalRing.maximalIdeal_le_jacobson _)
  refine (hKk k).trans (iSup₂_le fun f hf => ?_)
  rintro _ ⟨τ, hτ, rfl⟩
  replace hf : f ∈ Submodule.span A (frobenius A p '' (maximalIdeal A : Ideal A)) := hk hf
  induction hf using Submodule.span_induction generalizing τ with
  | mem z hz =>
    obtain ⟨x, hx, rfl⟩ := hz
    rw [frobenius_def, mu_pow]
    exact Submodule.smul_mem_smul (hm ▸ Ideal.mem_map_of_mem _ hx) hτ
  | zero => rw [mu_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [mu_add]; exact add_mem (ha τ hτ) (hb τ hτ)
  | smul c z _ ha => rw [smul_eq_mul, mul_comm, ← mu_mul]; exact ha _ (hKmu c τ hτ)

omit hm [IsNoetherianRing A] [IsNoetherianRing B] [IsLocalRing A] [IsLocalRing B] [Module.Flat A B] in
theorem relation_of_injective (hi : Function.Injective (relPhi p (A := A) (B := B))) (h : Fr p A →ₗ[A] A)
    {r : ℕ} (w : Fin r → B) (β : Fin r → A) (e : ∑ i, w i ^ p * algebraMap A B (β i) = 0) :
    ∑ i, w i * algebraMap A B (h (toFr p (β i))) = 0 := by
  have h0 : relPhi p (∑ i, w i ⊗ₜ[A] toFr p (β i)) = relPhi p (A := A) (B := B) 0 := by
    rw [map_sum, map_zero]
    simp only [relPhi_tmul]
    rw [← map_sum, e, map_zero]
  have := congrArg (((Algebra.linearMap A B).comp h).liftBaseChange B) (hi h0)
  simpa using this

omit hm [IsNoetherianRing A] [IsNoetherianRing B] [IsLocalRing A] [IsLocalRing B] [Module.Flat A B] in
theorem exists_expansion (hs : Function.Surjective (relPhi p (A := A) (B := B))) (c : B) :
    ∃ (r : ℕ) (w : Fin r → B) (β : Fin r → A), c = ∑ i, w i ^ p * algebraMap A B (β i) := by
  obtain ⟨τ, hτ⟩ := hs (toFr p c)
  suffices ∀ τ : B ⊗[A] Fr p A, ∃ (r : ℕ) (w : Fin r → B) (β : Fin r → A),
      (toFr p).symm (relPhi p τ) = ∑ i, w i ^ p * algebraMap A B (β i) by
    obtain ⟨r, w, β, e⟩ := this τ
    exact ⟨r, w, β, by rw [← e, hτ]; simp⟩
  clear hτ
  intro τ
  induction τ using TensorProduct.induction_on with
  | zero => exact ⟨0, ![], ![], by simp⟩
  | tmul w m =>
    obtain ⟨m, rfl⟩ := (toFr p).surjective m
    exact ⟨1, ![w], ![m], by simp⟩
  | add x y hx hy =>
    obtain ⟨r, w, β, e⟩ := hx; obtain ⟨r', w', β', e'⟩ := hy
    exact ⟨r + r', Fin.append w w', Fin.append β β', by simp [Fin.sum_univ_add, e, e']⟩

end
end ArtinAllFieldsProofs.YNice
