import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.ZetaIntegrals.InverseTransposeDual

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator
namespace GeneralLinearForms.Proofs₂.InverseTranspose₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.GammaMultiplicativity
open GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue₂ (comm1 uni_jFin)
open GeneralLinearForms.Proofs₂.UnramifiedPlacesFactorisation (localComponent_off_eq_one off_mul uni_inv uni_one)
open GeneralLinearForms.Proofs₂.DualFactorisationAtPlaces (transposeInv_mul_eq th_mul transposeInv_one_eq map_transposeInv_eq map_th)
open GeneralLinearForms.Proofs₂.TestFunctionConstruction (localComponent_upperBlock archComponent_upperBlock_eq uni_up)
open GeneralLinearForms.Proofs₂.TorusLaurentExpansion (upperLeftEmbedding_mem_maximalCompact)
variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

def IsRightSphericalAt (u : Pl k) (κ : G k n → ℂ) : Prop := ∀ x ∈ KO u n, ∀ g, κ (g * finitePlaceEmbedding u x) = κ g
def IsLeftUnipotentInvariantPair (u : Pl k) (κ : G k (m + 1) → ℂ) (κ' : G k m → ℂ) : Prop :=
  ∀ y : GL (Fin m) (u.adicCompletion k), Uni y → ∀ g g', κ (finitePlaceEmbedding u (up m.le_succ y) * g) * κ' (finitePlaceEmbedding u y * g') = κ g * κ' g'
noncomputable def eraseComponents (l : List (Pl k)) (h : G k n) : G k n := l.foldr (fun u g => off u g) h

theorem product_eq_erase_component (hc : St_cmp) (hm : St_mat) {u : Pl k} {κ : G k (m + 1) → ℂ} {κ' : G k m → ℂ} (r : IsRightSphericalAt u κ) (r' : IsRightSphericalAt u κ') (l : IsLeftUnipotentInvariantPair u κ κ')
    {h : G k m} (hN : NK u h) : κ (up m.le_succ h) * κ' h = κ (off u (up m.le_succ h)) * κ' (off u h) := by
  obtain ⟨y, hy, hx⟩ := hN
  have e : finitePlaceEmbedding u y⁻¹ * off u h * finitePlaceEmbedding u (y * gv u h) = h := by
    rw [← comm1 hc (localComponent_off_eq_one hc u h), mul_assoc, ← map_mul, inv_mul_cancel_left, off_mul]
  have e' : finitePlaceEmbedding u (up m.le_succ y⁻¹) * off u (up m.le_succ h) * finitePlaceEmbedding u (up m.le_succ (y * gv u h)) = up m.le_succ h := by
    rw [← up_jFin hc hm, ← up_jFin hc hm, ← up_off hc hm, ← map_mul, ← map_mul, e]
  calc κ (up m.le_succ h) * κ' h = κ (finitePlaceEmbedding u (up m.le_succ y⁻¹) * off u (up m.le_succ h) * finitePlaceEmbedding u (up m.le_succ (y * gv u h))) *
        κ' (finitePlaceEmbedding u y⁻¹ * off u h * finitePlaceEmbedding u (y * gv u h)) := by rw [e', e]
    _ = _ := by rw [r _ (upperLeftEmbedding_mem_maximalCompact hc hm u hx), r' _ hx, l _ (uni_inv hm hy)]

theorem isRightSphericalAt_comp_erase (hc : St_cmp) {u w : Pl k} (h : u ≠ w) {κ : G k n → ℂ} (r : IsRightSphericalAt w κ) : IsRightSphericalAt w (κ ∘ off u) := fun x hx g => by
  show κ (off u (g * finitePlaceEmbedding w x)) = κ (off u g)
  rw [off_right hc (((hc k n).jF w x).2.2 u h), r x hx]

theorem leftInvariant_comp_erase (hc : St_cmp) {u w : Pl k} (h : u ≠ w) {κ : G k (m + 1) → ℂ} {κ' : G k m → ℂ} (l : IsLeftUnipotentInvariantPair w κ κ') : IsLeftUnipotentInvariantPair w (κ ∘ off u) (κ' ∘ off u) :=
  fun y hy g g' => by
  show κ (off u (_ * g)) * κ' (off u (_ * g')) = κ (off u g) * κ' (off u g')
  rw [off_left (((hc k (m + 1)).jF w _).2.2 u h), off_left (((hc k m).jF w _).2.2 u h), l y hy]

theorem core1 (hc : St_cmp) (hm : St_mat) (l : List (Pl k)) : l.Nodup → ∀ (κ : G k (m + 1) → ℂ) (κ' : G k m → ℂ),
    (∀ u ∈ l, IsRightSphericalAt u κ ∧ IsRightSphericalAt u κ' ∧ IsLeftUnipotentInvariantPair u κ κ') → ∀ h : G k m, (∀ u ∈ l, NK u h) →
    κ (up m.le_succ h) * κ' h = κ (eraseComponents l (up m.le_succ h)) * κ' (eraseComponents l h) := by
  induction l with
  | nil => intro _ κ κ' _ h _; rfl
  | cons u l ih =>
    intro hn κ κ' H h hN
    rw [List.nodup_cons] at hn
    have hne : ∀ w ∈ l, u ≠ w := fun w hw e => hn.1 (e ▸ hw)
    obtain ⟨r, r', li⟩ := H u List.mem_cons_self
    rw [product_eq_erase_component hc hm r r' li (hN u List.mem_cons_self)]
    exact ih hn.2 (κ ∘ off u) (κ' ∘ off u) (fun w hw => by
      obtain ⟨a, b, c⟩ := H w (List.mem_cons_of_mem _ hw)
      exact ⟨isRightSphericalAt_comp_erase hc (hne w hw) a, isRightSphericalAt_comp_erase hc (hne w hw) b, leftInvariant_comp_erase hc (hne w hw) c⟩) h fun w hw => hN w (List.mem_cons_of_mem _ hw)

theorem localComponent_offL_eq_one (hc : St_cmp) (l : List (Pl k)) (h : G k n) : ∀ u ∈ l, gv u (eraseComponents l h) = 1 := by
  induction l with
  | nil => intro u hu; cases hu
  | cons w l ih =>
    intro u hu
    show gv u (off w (eraseComponents l h)) = 1
    by_cases e : u = w
    · subst e; exact localComponent_off_eq_one hc _ _
    · rw [localComponent_off_of_ne hc e]; exact ih u ((List.mem_cons.1 hu).resolve_left e)

theorem eraseComponents_involution (hc : St_cmp) (hm : St_mat) (l : List (Pl k)) : l.Nodup → ∀ κ : G k n → ℂ, (∀ u ∈ l, IsRightSphericalAt u κ) → ∀ g,
    κ (eraseComponents l (th g)) = κ (th (eraseComponents l g)) := by
  induction l with
  | nil => intro _ κ _ g; rfl
  | cons u l ih =>
    intro hn κ H g
    rw [List.nodup_cons] at hn
    have hne : ∀ w ∈ l, u ≠ w := fun w hw e => hn.1 (e ▸ hw)
    have a := ih hn.2 (κ ∘ off u) (fun w hw => isRightSphericalAt_comp_erase hc (hne w hw) (H w (List.mem_cons_of_mem _ hw))) g
    show κ (off u (eraseComponents l (th g))) = κ (th (off u (eraseComponents l g)))
    rw [← off_th hc hm, H u List.mem_cons_self _ (involution_one_mem_maximalCompact hm u)]
    exact a

theorem isRightSphericalAt_comp_involution (hc : St_cmp) {u : Pl k} {κ : G k n → ℂ} (r : IsRightSphericalAt u κ) : IsRightSphericalAt u (κ ∘ th) := fun x hx g => by
  show κ (th (g * finitePlaceEmbedding u x)) = κ (th g)
  rw [th_mul, inverseTranspose_jFin hc, r _ (inverseTranspose_mem_maximalCompact₂ hc hx)]

theorem sup_inv (hm : St_mat) {R : Type} [CommRing R] {Y : GL (Fin n) R} (hY : Uni Y) : sup 0 Y⁻¹ = - sup 0 Y := by
  have a := (hm R n).sup 0 Y⁻¹ Y (uni_inv hm hY) hY
  have b := (hm R n).sup 0 (1 : GL (Fin n) R) 1 (uni_one hm) (uni_one hm)
  rw [mul_one] at b
  rw [inv_mul_cancel] at a
  have b' : sup 0 (1 : GL (Fin n) R) = 0 := by simpa using b
  rw [b'] at a
  exact eq_neg_of_add_eq_zero_left a.symm

theorem leftInvariant_of_equivariant (hb : St_bas) (hc : St_cmp) (hm : St_mat) {v u : Pl k} (huv : u ≠ v) {c : k} {κ : G k (m + 1) → ℂ} {κ' : G k m → ℂ}
    (H : ∀ Y : G k (m + 1), Uni Y → gv v Y = 1 → ∀ g, κ (Y * g) = psi (algebraMap k _ c * sup 0 Y) * κ g)
    (H' : ∀ Y : G k m, Uni Y → gv v Y = 1 → ∀ g, κ' (Y * g) = psi (algebraMap k _ (-c) * sup 0 Y) * κ' g) : IsLeftUnipotentInvariantPair u κ κ' := by
  intro y hy g g'
  have uY : Uni (finitePlaceEmbedding u (up m.le_succ y) : G k (m + 1)) := uni_jFin hb hc u (uni_up hm hy)
  have vY : gv v (finitePlaceEmbedding u (up m.le_succ y) : G k (m + 1)) = 1 := ((hc k (m + 1)).jF u _).2.2 v huv.symm
  have s : sup 0 (finitePlaceEmbedding u (up m.le_succ y) : G k (m + 1)) = sup 0 (finitePlaceEmbedding u y : G k m) := by
    rw [← up_jFin hc hm, ((hm (Ad k) (m + 1)).up m m.le_succ _).2.2.2.1]
  rw [H _ uY vY, H' _ (uni_jFin hb hc u hy) (((hc k m).jF u _).2.2 v huv.symm)]
  by_cases h0 : κ g = 0
  · simp [h0]
  have a := H _ (uni_inv hm uY) (by rw [map_inv, vY, inv_one]) (finitePlaceEmbedding u (up m.le_succ y) * g)
  rw [inv_mul_cancel_left, H _ uY vY, sup_inv hm uY, s] at a
  have e : algebraMap k (Ad k) (-c) * sup 0 (finitePlaceEmbedding u y : G k m) = algebraMap k (Ad k) c * -sup 0 (finitePlaceEmbedding u y : G k m) := by
    rw [map_neg]; ring
  rw [s, e]
  have a' : psi (algebraMap k (Ad k) c * -sup 0 (finitePlaceEmbedding u y : G k m)) * psi (algebraMap k (Ad k) c * sup 0 (finitePlaceEmbedding u y : G k m)) = 1 := by
    apply mul_right_cancel₀ h0; rw [one_mul, mul_assoc, ← a]
  linear_combination (κ g * κ' g') * a'

end GeneralLinearForms.Proofs₂.InverseTranspose₂
