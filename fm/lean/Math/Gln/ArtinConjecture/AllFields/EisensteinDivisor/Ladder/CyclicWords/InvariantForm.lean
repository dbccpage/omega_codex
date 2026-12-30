import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.CyclicWords.LowOrderComputation
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.EisensteinLadder.Low
variable {n : ℕ} {R S Γ ι J J' : Type} [CommRing R] [CommRing S] [Monoid Γ] [Fintype ι] [DecidableEq ι]
  [Fintype J] [Fintype J']

section
variable {c : Γ → ι → R} {f : ι → Γ} (hf : IsUnit (frameDet c f)) {z : J → R} {γ : J → Γ} (hz : IsRel c z γ)
include hf hz

theorem sum_relation_tup_eq_frameDet_mul (F : Γ → R) :
    ∑ j, z j * ∑ i, rel c (tup f (γ j)) i * F (tup f (γ j) i) = frameDet c f * ∑ j, z j * F (γ j) := by
  obtain ⟨w, hw⟩ := Matrix.mulVec_surjective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 hf) (F ∘ f)
  have h0 : ∀ e, F (f e) - ∑ a, c (f e) a * w a = 0 := fun e => sub_eq_zero.2 (congrFun hw e).symm
  have key : ∀ {J : Type} [Fintype J] {z : J → R} {γ : J → Γ}, IsRel c z γ →
      ∑ j, z j * F (γ j) = ∑ j, z j * (F (γ j) - ∑ a, c (γ j) a * w a) := fun hz => by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp [← mul_assoc, ← Finset.sum_mul, hz _]
  rw [key hz, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [key (isRel_rel _ _)]
  simp [h0, mul_left_comm]

theorem bil_onRel_tup_eq_frameDet_sq_mul {z' : J' → R} {γ' : J' → Γ} (hz' : IsRel c z' γ') (b : Γ → Γ → R) :
    bil (fun g h => onRel c b (tup f g) (tup f h)) z γ z' γ' = frameDet c f ^ 2 * bil b z γ z' γ' := by
  have key : ∀ {J J' : Type} [Fintype J] [Fintype J'] {z : J → R} {γ : J → Γ}, IsRel c z γ → ∀ b (z' : J' → R) γ',
      ∑ j, z j * bil b (rel c (tup f (γ j))) (tup f (γ j)) z' γ' = frameDet c f * bil b z γ z' γ' := fun hz b z' γ' => by
    simp only [bil_eq]
    exact sum_relation_tup_eq_frameDet_mul hf hz fun g => ∑ j, z' j * b g (γ' j)
  rw [bil_eq, sq, mul_assoc, ← key hz, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [onRel_eq, bil_swap b]
  rw [key hz', mul_left_comm]
end

variable {x : ConeRepresentation n Γ R} {f : Levi n → Γ} {b : Γ → Γ → R}

theorem Inv.smul (h : Inv x b) (s : R) : Inv x fun g h => s * b g h := by simpa using h.comb h s 0

theorem Inv.tup (h : Inv x b) (hf : IsUnit (frameDet (levi x) f)) :
    Inv x fun g h => onRel (levi x) b (tup f g) (tup f h) :=
  ⟨fun _ _ => onRel_comm _ h.symm _ _, fun hz hz' u => by
    rw [bil_onRel_tup_eq_frameDet_sq_mul hf (hz.mul_right u) hz', bil_onRel_tup_eq_frameDet_sq_mul hf hz (hz'.mul_left u), h.inv hz hz']⟩

theorem inv_of_onRel (hf : IsUnit (frameDet (levi x) f)) (hs : ∀ g h, b g h = b h g)
    (h : ∀ u g h, onRel (levi x) (fun g h => b (g * u) h) g h = onRel (levi x) (fun g h => b g (u * h)) g h) :
    Inv x b := by
  refine ⟨hs, fun hz hz' u => (hf.pow 2).mul_left_cancel ?_⟩
  refine (bil_onRel_tup_eq_frameDet_sq_mul hf hz hz' fun g h => b (g * u) h).symm.trans (.trans ?_ (bil_onRel_tup_eq_frameDet_sq_mul hf hz hz' fun g h => b g (u * h)))
  simp only [h]

theorem map_onRel (φ : R →+* S) (x : ConeRepresentation n Γ R) (b g h) :
    φ (onRel (levi x) b g h) = onRel (levi (x.push φ)) (fun g h => φ (b g h)) g h := by
  have : ∀ g i, φ (rel (levi x) g i) = rel (levi (x.push φ)) g i := fun g i => by
    unfold rel
    rw [φ.map_det]; congr 1; ext j a
    cases a <;> simp [levi]
  simp only [onRel, map_sum, map_mul, this]

theorem map_e0 (φ : R →+* S) (x : ConeRepresentation n Γ R) (g h) : φ (e0 x g h) = e0 (x.push φ) g h := by
  rw [e0, map_onRel, e0]
  congr 1; ext; simp [Cone.cross, apply_ite φ]

theorem map_phi (φ : R →+* S) (x : ConeRepresentation n Γ R) (b q) :
    φ (phi x (onRel (levi x) b) q) = phi (x.push φ) (onRel (levi (x.push φ)) fun g h => φ (b g h)) q := by
  simp only [phi, map_sub, map_mul, map_onRel, map_e0]

theorem map_leviDet (φ : R →+* S) (x : ConeRepresentation n Γ R) (f) : φ (frameDet (levi x) f) = frameDet (levi (x.push φ)) f :=
  map_frameDet _ _ _

theorem phi_smul (x : ConeRepresentation n Γ R) (s : R) (b : Γ → Γ → R) (q) :
    phi x (onRel (levi x) fun g h => s * b g h) q = s * phi x (onRel (levi x) b) q := by
  simp only [phi, onRel_eq, bil_smul]; ring

theorem exists_e0_tup_ne_zero {K : Type} [Field K] (x : ConeRepresentation n Γ K) (r : Fin n) {F : Full n → Γ} (hF : frameDet (full x) F ≠ 0)
    (hf : frameDet (levi x) f ≠ 0) : ∃ a a', e0 x (tup f (F a)) (tup f (F a')) ≠ 0 := by
  have key : ∀ c : Full n, ∃ z : Full n → K, ∑ j, z j • x (F j) = unit c := fun c => by
    obtain ⟨z, hz⟩ := Matrix.vecMul_surjective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 hF.isUnit)
      fun a => (unit c).m a.1 a.2
    exact ⟨z, by ext i k; rw [sum_m]; exact congrFun hz (i, k)⟩
  choose z hz using key
  have hr : ∀ c : Full n, ¬ Same c.1 c.2 → IsRel (levi x) (z c) F := fun c hc => isRel_iff.2 (hz c ▸ off_unit hc)
  have h := bil_onRel_tup_eq_frameDet_sq_mul hf.isUnit (hr (r.castSucc, Fin.last n) (by simp [Same])) (hr (Fin.last n, r.castSucc) (by simp [Same]))
    fun g h => (x g).cross (x h)
  have h1 := cross_unit (R := K) r r 1 1
  rw [mul_one, mul_one] at h1
  rw [bil_cross, hz, hz, h1] at h
  by_contra! h0
  unfold e0 at h0
  exact hf (by simpa [bil, h0] using h.symm)

def quad (g h g' h' : Option (Levi n) → Γ) : Quad n Γ
  | false, false => g
  | false, true => h
  | true, false => g'
  | true, true => h'

theorem Inv.ref (hb : Inv x b) (hf : IsUnit (frameDet (levi x) f)) (g₀ h₀ : Option (Levi n) → Γ) {B : Γ → Γ → R}
    (hB : ∀ g h, B g h = phi x (onRel (levi x) b) (quad (Low.tup f g) (Low.tup f h) g₀ h₀)) :
    Inv x B ∧ ∀ q, phi x (onRel (levi x) B) q = frameDet (levi x) f ^ 2 * e0 x g₀ h₀ * phi x (onRel (levi x) b) q := by
  obtain rfl : B = fun g h => onRel (levi x)
      (fun g h => e0 x g₀ h₀ * b g h - onRel (levi x) b g₀ h₀ * (x g).cross (x h)) (Low.tup f g) (Low.tup f h) := by
    ext g h
    rw [hB, onRel_eq _ _ (Low.tup f g), bil_comb, mul_comm (e0 _ _ _)]
    rfl
  refine ⟨(hb.comb (inv_cross x) _ _).tup hf, fun q => ?_⟩
  have : ∀ (s t : R) g h, onRel (levi x) (fun g h => onRel (levi x) (fun g h => s * b g h - t * (x g).cross (x h))
      (Low.tup f g) (Low.tup f h)) g h = frameDet (levi x) f ^ 2 * (s * onRel (levi x) b g h - t * e0 x g h) :=
    fun s t g h => (bil_onRel_tup_eq_frameDet_sq_mul hf (isRel_rel _ _) (isRel_rel _ _) _).trans (congrArg _ (bil_comb ..))
  simp only [phi, this]
  ring

theorem e0_mem (T : Subring R) (x : ConeRepresentation n Γ R) {g h : Option (Levi n) → Γ} (hg : ∀ l i k, (x (g l)).m i k ∈ T)
    (hh : ∀ l i k, (x (h l)).m i k ∈ T) : e0 x g h ∈ T := by
  have h1 := rel_mem T (c := levi x) (g := g) fun l a => hg l a.1.1 a.1.2
  have h2 := rel_mem T (c := levi x) (g := h) fun l a => hh l a.1.1 a.1.2
  unfold e0 onRel Cone.cross
  refine T.sum_mem fun l _ => T.sum_mem fun l' _ => T.mul_mem (T.mul_mem (h1 l) (h2 l'))
    (T.sum_mem fun i _ => T.sum_mem fun k _ => ?_)
  split_ifs
  exacts [zero_mem _, mul_mem (hg l i k) (hh l' k i)]

open IsLocalRing in
theorem exists_form {A Ω : Type} [CommRing A] [Field Ω] [IsLocalRing R] (r : Fin n) (j : A →+* Ω)
    (hj : Function.Injective j) (π : A →+* R) (x : ConeRepresentation n Γ A) {e : Γ → Γ → Ω} (he : Inv (x.push j) e)
    {s : Quad n Γ → A} (hs : ∀ q, j (s q) = phi (x.push j) (onRel (levi (x.push j)) e) q) (𝒟 : Fields R)
    (hloc : ∀ q, Local 𝒟 (x.push π) q.members (π (s q))) {F : Full n → Γ}
    (hF : frameDet (full ((x.push π).push (residue R))) F ≠ 0) :
    ∃ b, IsInvForm (x.push π) b ∧ (∀ g h, Local 𝒟 (x.push π) (Set.range F ∪ {g, h}) (b g h)) ∧
      ∀ q, phi (x.push π) (onRel (levi (x.push π)) b) q = π (s q) := by
  obtain ⟨σ, hf⟩ := exists_levi_frame _ hF
  obtain ⟨a, a', hE⟩ := exists_e0_tup_ne_zero _ r hF hf
  rw [← map_leviDet, residue_ne_zero_iff_isUnit] at hf
  rw [← map_e0, residue_ne_zero_iff_isUnit] at hE
  have hfj : IsUnit (frameDet (levi (x.push j)) (F ∘ σ)) := by
    rw [← map_leviDet, isUnit_iff_ne_zero, map_ne_zero_iff _ hj]
    exact fun h => hf.ne_zero (by rw [← map_leviDet, h, map_zero])
  let B : Γ → Γ → A := fun g h => s (quad (tup (F ∘ σ) g) (tup (F ∘ σ) h) (tup (F ∘ σ) (F a)) (tup (F ∘ σ) (F a')))
  obtain ⟨h1, h2⟩ := he.ref hfj _ _ (B := fun g h => j (B g h)) fun g h => hs _
  have h3 : Inv (x.push π) fun g h => π (B g h) := by
    refine inv_of_onRel hf (fun g h => congrArg π (hj (h1.symm g h))) fun u g h => ?_
    rw [← map_onRel, ← map_onRel]
    refine congrArg π (hj ?_)
    rw [map_onRel, map_onRel]
    exact h1.inv (isRel_rel _ _) (isRel_rel _ _) u
  obtain ⟨v, hv⟩ := ((hf.pow 2).mul hE).exists_left_inv
  refine ⟨fun g h => v * π (B g h), inv_iff.2 (h3.smul v), fun g h ξ hξ h0 => ?_, fun q => ?_⟩
  · have ht : ∀ k ∈ Set.range F ∪ {g, h}, ∀ l i i', (x.push π (tup (F ∘ σ) k l)).m i i' ∈ consts ξ :=
      fun k hk => Option.forall.2 ⟨h0 k hk, fun l => h0 _ (.inl ⟨σ l, rfl⟩)⟩
    have hF := fun a => ht (F a) (.inl ⟨a, rfl⟩)
    refine (consts ξ).mul_mem ?_ (hloc _ ξ hξ ?_)
    · refine (ξ.leibniz_of_mul_eq_one hv).trans (smul_eq_zero_of_right _ ((consts ξ).mul_mem (pow_mem ?_ _) ?_))
      · exact det_mem (consts ξ) (Matrix.of fun l => levi (x.push π) ((F ∘ σ) l)) fun l c => hF a (some l) c.1.1 c.1.2
      · exact e0_mem (consts ξ) (x.push π) (hF a) (hF a')
    · rintro _ ⟨_ | _, _ | _, l, rfl⟩
      exacts [ht g (by simp) l, ht h (by simp) l, hF a l, hF a' l]
  · have := h2 q
    rw [← map_phi, ← hs, ← map_e0, ← map_leviDet, ← map_pow, ← map_mul, ← map_mul] at this
    rw [phi_smul, ← map_phi, hj this, map_mul, map_mul, map_pow, map_leviDet, map_e0, ← mul_assoc, hv, one_mul]

theorem lowReady_of_ker {K : Type} [CommRing K] {φ : R →+* S} {ψ : R →+* K} (h : ∀ a, ψ a = 0 ↔ φ a = 0)
    {ℓ : LowLetters n → Γ} (hr : LowReady (x.push φ) ℓ) : LowReady (x.push ψ) ℓ where
  frame h0 := hr.frame <| (map_frameDet φ (full x) _).symm.trans <| (h _).1 <| (map_frameDet ψ (full x) _).trans h0
  reg a i j := by rw [← map_reg, Ne, h, map_reg]; exact hr.reg a i j
  triv j := by
    ext i k
    have h1 := congrArg (fun y => y.m i k) (hr.triv j)
    have h2 := h ((x (ℓ (.inr (.inl j)))).m i k - (1 : Matrix _ _ R) i k)
    simp only [map_sub, sub_eq_zero, Matrix.one_apply, apply_ite ψ, apply_ite φ, map_one, map_zero] at h2
    exact h2.2 h1

end ArtinAllFields.EisensteinLadder.Low
