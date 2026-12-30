import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Residues.PowerSeries
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.StationaryPhase.TeichmullerMap
noncomputable section
open Filter Topology
open scoped Matrix
namespace ArtinSoluble.P.LubinTateResidues
open Phase Phase.LT
set_option linter.unusedSectionVars false
variable {p : ℕ} [hp : Fact p.Prime] {C : Type} [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C]
  [CompleteSpace C] {B : Boundary p C} {f : ℕ} {κ : Type} [Field κ] [Fintype κ] [CharP κ p] {L : Cover B f κ} {n : ℕ}
  {d : Type} [Fintype d] [DecidableEq d]
local notation "𝕠" => WittVector p κ

section Ser
variable {σ : Type} [Fintype σ] [DecidableEq σ] {r r' : ℝ} {F G : (σ → C) → C}

def Ser (r : ℝ) (F : (σ → C) → C) : Prop := ∃ a, ConvOn r a ∧ ∀ z, ‖z‖ ≤ r → F z = sumAt a z

theorem Ser.mono (h : Ser r F) (h0 : 0 ≤ r') (k : r' ≤ r) : Ser r' F :=
  Exists.imp (fun _ h => ⟨conv_mono h.1 h0 k, fun z hz => h.2 z (hz.trans k)⟩) h

theorem Ser.zero : Ser r fun _ : σ → C => 0 := ⟨0, conv_zero, by simp⟩

theorem Ser.add (h0 : 0 ≤ r) (c : C) (h : Ser r F) (k : Ser r G) : Ser r fun z => c * F z + G z := by
  obtain ⟨a, ha, ea⟩ := h; obtain ⟨b, hb, eb⟩ := k
  exact ⟨_, conv_add h0 c ha hb, fun z hz => by simp only [sumAt_add c ha hb hz, ea z hz, eb z hz]⟩

theorem Ser.subst (h : Ser r F) (h0 : 0 < r) {g : Matrix σ σ C} (hg : ∀ i j, ‖g i j‖ ≤ 1) {w} (hw : ‖w‖ ≤ r)
    (e : ∀ z, ‖z‖ ≤ r → G z = F (g *ᵥ z + w)) : Ser r G := by
  obtain ⟨a, ha, ea⟩ := h
  obtain ⟨b, hb, eb, -⟩ := exists_subst ha h0 hg hw
  exact ⟨b, hb, fun z hz => by rw [e z hz, ea _ (norm_add_le_of_le_ultrametric₄ ((norm_mulVec hg z).trans hz) hw), eb z hz]⟩

theorem ppos (h : ℕ) : 0 < (p : ℝ)⁻¹ ^ h := pow_pos (inv_pos.2 pR0) h
theorem inv_prime_lt_one₆ : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ pR

theorem Ser.shrink {h h' : ℕ} (H : Ser ((p : ℝ)⁻¹ ^ h) F) (k : h ≤ h') : Ser ((p : ℝ)⁻¹ ^ h') F :=
  H.mono (ppos _).le (pow_le_pow_of_le_one (by positivity) inv_prime_lt_one₆.le k)
end Ser

theorem norm_type_le (j) (a : 𝕠) : ‖B.type L.τ₀ j a‖ ≤ 1 := B.norm_j _

theorem norm_type_le_iff {j h : ℕ} {a : 𝕠} : ‖B.type L.τ₀ j a‖ ≤ (p : ℝ)⁻¹ ^ h ↔ (p : 𝕠) ^ h ∣ a := by
  refine ⟨fun k => ?_, ?_⟩
  · by_cases h0 : a = 0
    · simp [h0]
    obtain ⟨m, u, rfl⟩ := a.exists_eq_pow_p_mul' h0
    have := nmul' k (norm_type_le (L := L) j ↑u⁻¹)
    rw [← map_mul, Units.mul_inv_cancel_right, map_pow, map_natCast, norm_pow, B.norm_prime_eq_inv₈] at this
    exact (pow_dvd_pow _ ((pow_le_pow_iff_right_of_lt_one₀ (inv_pos.2 pR0) inv_prime_lt_one₆).1 this)).mul_right _
  · rintro ⟨c, rfl⟩
    rw [map_mul]; exact nmul' (by simp [B.norm_prime_eq_inv₈]) (norm_type_le _ _)

theorem charZero (_ : Boundary p C) : CharZero C := charZero_of_injective_algebraMap (algebraMap (PadicAlgCl p) C).injective

theorem type_inj {j s s' : ℕ} (h : s < f) (h' : s' < f) (e : ∀ a, B.type L.τ₀ (j + s) a = B.type L.τ₀ (j + s') a) : s = s' := by
  have := charZero B
  have inj : Function.Injective B.j := (injective_iff_map_eq_zero _).2 fun a e => by_contra fun h0 => by
    obtain ⟨m, u, rfl⟩ := a.exists_eq_pow_p_mul' h0
    simp [hp.1.ne_zero, (u.isUnit.map B.j).ne_zero] at e
  have k (x : κ) : x ^ p ^ s = x ^ p ^ s' := (iterateFrobenius κ p j).injective <| L.τ₀.injective <| by
    have := congrArg (·.coeff 0) (inj (e (WittVector.teichmuller p x)))
    simp only [WittVector.map_coeff, WittVector.teichmuller_coeff_zero, RingHom.comp_apply, iterateFrobenius_add_apply] at this
    exact this
  have := Polynomial.eq_of_natDegree_lt_card_of_eval_eq (.X ^ p ^ s) (.X ^ p ^ s') (Function.injective_id (α := κ))
    (by simpa) (by simp [L.card, Nat.pow_lt_pow_iff_right hp.1.one_lt, h, h'])
  exact Nat.pow_right_injective hp.1.two_le (by simpa using congrArg Polynomial.natDegree this)

variable (L n) in
def movingEmbeddings : (d → 𝕠) →+ d × Fin (f - 1) → C := .mk' (fun a s => B.type L.τ₀ (n + 1 + s.2) (a s.1)) fun _ _ => by ext; simp

theorem zz_apply_eq_type (a : d → 𝕠) (s) : movingEmbeddings L n a s = B.type L.τ₀ (n + 1 + s.2) (a s.1) := rfl

theorem norm_zz_le_iff_dvd {a : d → 𝕠} {h : ℕ} : ‖movingEmbeddings L n a‖ ≤ (p : ℝ)⁻¹ ^ h ↔ ∀ i, (p : 𝕠) ^ h ∣ a i := by
  have : Nonempty (Fin (f - 1)) := ⟨0, by have := L.two_le; omega⟩
  simp only [pi_norm_le_iff_of_nonneg (ppos h).le, zz_apply_eq_type, norm_type_le_iff, Prod.forall, forall_const]

theorem span_range_zz : Submodule.span C (.range (movingEmbeddings L n (d := d))) = ⊤ := by
  refine (span_flip_eq_top_iff_linearIndependent (f := fun s a => movingEmbeddings L n a s)).2 (Fintype.linearIndependent_iff.2 fun c e ⟨i, s⟩ => ?_)
  refine Fintype.linearIndependent_iff.1 ((linearIndependent_monoidHom 𝕠 C).comp
    (fun s : Fin (f - 1) => (B.type L.τ₀ (n + 1 + s)).toMonoidHom)
    fun s s' e => Fin.ext (type_inj (L := L) (j := n + 1) (by omega) (by omega) fun a => congrArg (fun φ : 𝕠 →* C => φ a) e))
    (fun s => c (i, s)) (funext fun a => ?_) s
  simpa [zz_apply_eq_type, Fintype.sum_prod_type, Pi.single_apply, apply_ite] using congrFun e (Pi.single i a)

variable {Ψ Ψ' : (d × Fin (f - 1) → C) → C} {Φ : (d → WittVector p κ) → C}

theorem Ser.eq {h : ℕ} (H : Ser ((p : ℝ)⁻¹ ^ h) Ψ) (H' : Ser ((p : ℝ)⁻¹ ^ h) Ψ')
    (e : ∀ a : d → 𝕠, (∀ i, (p : 𝕠) ^ h ∣ a i) → Ψ (movingEmbeddings L n a) = Ψ' (movingEmbeddings L n a)) {z} (hz : ‖z‖ ≤ (p : ℝ)⁻¹ ^ h) : Ψ z = Ψ' z := by
  have := charZero B
  obtain ⟨a, ha, ea⟩ := H; obtain ⟨b, hb, eb⟩ := H'
  rw [ea z hz, eb z hz, series_eq (movingEmbeddings L n) span_range_zz (π := p) (by simp [hp.1.ne_zero]) (B.norm_prime_eq_inv₈ ▸ inv_prime_lt_one₆) (ppos h) ha hb]
  intro x j
  rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul, ← map_nsmul]
  intro k
  rw [← ea _ k, ← eb _ k, e _ (norm_zz_le_iff_dvd.1 k)]

variable (L n Ψ) in
def Ana : Prop := ∀ᶠ h : ℕ in atTop, ∀ b, Ser ((p : ℝ)⁻¹ ^ h) fun z => Ψ (movingEmbeddings L n b + z)

theorem Ana.isAnalytic (H : Ana L n Ψ) : L.IsAnalytic n fun b => Ψ (movingEmbeddings L n b) := by
  obtain ⟨h, H⟩ := Eventually.exists H
  choose A hA e using H
  exact ⟨A, h, fun b => ⟨hA b, fun a ha => (congrArg Ψ (map_add ..)).trans (e b _ (norm_zz_le_iff_dvd.2 ha))⟩⟩

theorem exists_ana_comp_zz_of_isAnalytic (H : L.IsAnalytic n Φ) : ∃ Ψ, Ana L n Ψ ∧ Φ = fun b => Ψ (movingEmbeddings L n b) := by
  obtain ⟨A, h, H⟩ := H
  let β (w) : d → 𝕠 := Classical.epsilon fun b => ‖w - movingEmbeddings L n b‖ ≤ (p : ℝ)⁻¹ ^ h
  have h1 b : ‖movingEmbeddings L n b - movingEmbeddings L n (β (movingEmbeddings L n b))‖ ≤ (p : ℝ)⁻¹ ^ h :=
    Classical.epsilon_spec (p := fun c => ‖movingEmbeddings L n b - movingEmbeddings L n c‖ ≤ _) ⟨b, by simp⟩
  have h2 w z (hz : ‖z‖ ≤ (p : ℝ)⁻¹ ^ h) : β (w + z) = β w := congrArg Classical.epsilon <| funext fun b => by
    rw [add_sub_right_comm]; exact propext ⟨fun k => by simpa only [add_sub_cancel_right] using norm_sub_le_of_le_ultrametric₂ k hz, fun k => norm_add_le_of_le_ultrametric₄ k hz⟩
  refine ⟨fun w => sumAt (A (β w)) (w - movingEmbeddings L n (β w)), eventually_atTop.2 ⟨h, fun h' k b => Ser.shrink ?_ k⟩, funext fun b => ?_⟩
  · exact Ser.subst (F := sumAt (A (β (movingEmbeddings L n b)))) ⟨_, (H _).1, fun _ _ => rfl⟩ (ppos h) (g := 1)
      (fun i j => by rw [Matrix.one_apply]; split <;> simp) (h1 b) fun z hz => by
        simp only [h2 _ z hz, Matrix.one_mulVec]; congr 1; abel
  · simp only [← map_sub] at h1 ⊢
    exact Eq.trans (by simp) ((H (β (movingEmbeddings L n b))).2 _ (norm_zz_le_iff_dvd.1 (h1 b)))

theorem Ana.taylor (H : Ana L n Ψ) {A} (hA : L.IsTaylor n (fun b => Ψ (movingEmbeddings L n b)) A) :
    ∃ r > 0, ∀ b z, ‖z‖ ≤ r → Ψ (movingEmbeddings L n b + z) = sumAt (A b) z := by
  obtain ⟨h, hA⟩ := hA
  obtain ⟨h', k, H⟩ := ((eventually_ge_atTop h).and H).exists
  exact ⟨_, ppos h', fun b z => (H b).eq (L := L) (n := n) (Ser.shrink ⟨_, (hA b).1, fun _ _ => rfl⟩ k) fun a ha => by
    rw [← map_add]; exact (hA b).2 a fun i => (pow_dvd_pow _ k).trans (ha i)⟩

theorem Ana.sum {ι : Type} (s : Finset ι) (c : ι → C) {Ψ : ι → (d × Fin (f - 1) → C) → C} (H : ∀ i ∈ s, Ana L n (Ψ i)) :
    Ana L n fun z => ∑ i ∈ s, c i * Ψ i z := by
  classical
  induction s using Finset.induction with
  | empty => exact .of_forall fun _ _ => Ser.zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [Finset.forall_mem_insert] at H
    filter_upwards [H.1, ih H.2] with h k k' b using (k b).add (ppos h).le _ (k' b)

variable (L n) in
def blockEmbeddingMatrix (g : Matrix d d 𝕠) : Matrix (d × Fin (f - 1)) (d × Fin (f - 1)) C :=
  .blockDiagonal fun s => g.map (B.type L.τ₀ (n + 1 + s))

theorem blockEmbeddingMatrix_mulVec (g : Matrix d d 𝕠) (z s) : (blockEmbeddingMatrix L n g *ᵥ z) s = ∑ j, B.type L.τ₀ (n + 1 + s.2) (g s.1 j) * z (j, s.2) := by
  simp [blockEmbeddingMatrix, Matrix.mulVec, dotProduct, Matrix.blockDiagonal_apply, Fintype.sum_prod_type]

theorem zz_mulVec_eq_blockEmbeddingMatrix_mulVec (g : Matrix d d 𝕠) (a) : movingEmbeddings L n (g *ᵥ a) = blockEmbeddingMatrix L n g *ᵥ movingEmbeddings L n a := by
  ext s; rw [blockEmbeddingMatrix_mulVec]; simp [zz_apply_eq_type, Matrix.mulVec, dotProduct]

theorem Ana.comp (H : Ana L n Ψ) (g : Matrix d d 𝕠) (c : d → 𝕠) : Ana L n fun z => Ψ (blockEmbeddingMatrix L n g *ᵥ z + movingEmbeddings L n c) := by
  filter_upwards [H] with h H b
  refine (H (g *ᵥ b + c)).subst (ppos h) (g := blockEmbeddingMatrix L n g) (w := 0) (fun i j => ?_) (by simp) fun z _ => ?_
  · rw [blockEmbeddingMatrix, Matrix.blockDiagonal_apply]; split <;> simp [norm_type_le]
  · simp only [map_add, zz_mulVec_eq_blockEmbeddingMatrix_mulVec, Matrix.mulVec_add]; congr 1; abel

end ArtinSoluble.P.LubinTateResidues
