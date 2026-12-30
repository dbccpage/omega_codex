import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.SphericalSquareEstimates

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.EigenfunctionDerivativeBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

section tr
variable {n : ℕ} {H : Type} [Group H] (j : GL (Fin n) ℝ →* H)

def pl (F : H → ℂ) (g : H) : GL (Fin n) ℝ → ℂ := fun x => F (g * j x)

theorem lie_tr (X : Matrix (Fin n) (Fin n) ℝ) (F : H → ℂ) (g : H) (x : GL (Fin n) ℝ) :
    lie (MonoidHom.id _) X (pl j F g) x = lie j X F (g * j x) := by
  unfold lie pl; simp only [MonoidHom.id_apply, map_mul, mul_assoc]

theorem elementaryDeriv_restriction (a b : Fin n) (F : H → ℂ) (g : H) :
    elementaryLieDerivative (MonoidHom.id _) a b (pl j F g) = pl j (elementaryLieDerivative j a b F) g := by
  funext x; unfold elementaryLieDerivative; rw [lie_tr, lie_tr]; rfl

theorem fold_tr (σ : Equiv.Perm (Fin n)) (u : ℂ) (F : H → ℂ) (g : H) (L : List (Fin n)) :
    L.foldr (fun b f x => elementaryLieDerivative (MonoidHom.id (GL (Fin n) ℝ)) (σ b) b f x +
      if σ b = b then (u + ((n : ℂ) - 1) / 2 - b.val) * f x else 0) (pl j F g) =
    pl j (L.foldr (fun b f x => elementaryLieDerivative j (σ b) b f x +
      if σ b = b then (u + ((n : ℂ) - 1) / 2 - b.val) * f x else 0) F) g := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    rw [List.foldr_cons, List.foldr_cons, ih, elementaryDeriv_restriction]; rfl

theorem cap_tr (u : ℂ) (F : H → ℂ) (g : H) (x : GL (Fin n) ℝ) :
    capelli (MonoidHom.id _) u (pl j F g) x = capelli j u F (g * j x) := by
  unfold capelli
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [fold_tr]; rfl

theorem smooth_restriction_of_smoothAt {F : H → ℂ} (hF : SmoothAt j F) (g : H) : IsSmoothOnRealGroup (pl j F g) := by
  intro x
  obtain ⟨Φ, h1, h2⟩ := hF (g * j x)
  refine ⟨Φ, h1, fun h => ?_⟩
  rw [← h2 h]; simp only [pl, MonoidHom.id_apply, map_mul, mul_assoc]

theorem inf_tr {F : H → ℂ} {l : Multiset ℂ} (hF : InfAt j F l) (g : H) :
    InfAt (MonoidHom.id _) (pl j F g) l :=
  ⟨hF.1, smooth_restriction_of_smoothAt j hF.2.1 g, fun u x => by rw [cap_tr, hF.2.2]; rfl⟩

theorem rot_tr {F : H → ℂ} (hF : IsSpecialOrthogonalInvariant j F) (g : H) : IsSpecialOrthogonalInvariant (MonoidHom.id _) (pl j F g) := by
  intro o h1 h2 x
  simp only [pl, MonoidHom.id_apply, map_mul, ← mul_assoc]
  exact hF o h1 h2 _
end tr

section pt
variable {k : Type} [Field k] [NumberField k] {n : ℕ} (j : GL (Fin n) ℝ →* G k n)

theorem wordDerivAlong_eq_wordDeriv_restriction (w : List (Fin n × Fin n)) (F : G k n → ℂ) (g : G k n) : wj j w F g = wd w (pl j F g) 1 := rfl

theorem sym (hso : St_so) {u : G k n → ℂ} (hs : SmoothAt j u) (hr : IsSpecialOrthogonalInvariant j u) (a b : Fin n) :
    wj j [(a, b)] u = wj j [(b, a)] u := by
  funext g
  rw [wordDerivAlong_eq_wordDeriv_restriction, wordDerivAlong_eq_wordDeriv_restriction, (hso n _ (smooth_restriction_of_smoothAt j hs g)).1 (rot_tr j hr g) a b]

theorem pt {c : Fin n → ℝ} {r : ℝ}
    (hc : ∀ (f : GL (Fin n) ℝ → ℂ) l, InfAt (MonoidHom.id _) f l → ∀ x,
      ∑ a, wd [(a, a)] f x = l.sum * f x ∧ ∑ a, ∑ b with a < b, (wd [(a, a), (b, b)] f x - wd [(b, a), (a, b)] f x) +
        ∑ a, c a * wd [(a, a)] f x = (l.esymm 2 - r) * f x)
    {u : G k n → ℂ} {l : Multiset ℂ} (hu : InfAt j u l) (g : G k n) :
    ∑ a, wj j [(a, a)] u g = l.sum * u g ∧
      ∑ a, ∑ b with a < b, (wj j [(a, a), (b, b)] u g - wj j [(b, a), (a, b)] u g) +
        ∑ a, c a * wj j [(a, a)] u g = (l.esymm 2 - r) * u g := by
  have h := hc _ l (inf_tr j hu g) 1
  have e : pl j u g 1 = u g := by simp [pl]
  rw [e] at h
  exact h
end pt

theorem e2_le {l : Multiset ℂ} {C : ℝ} (h : ∀ z ∈ l, ‖z‖ ≤ C) : ‖l.esymm 2‖ ≤ (l.card.choose 2 : ℝ) * C ^ 2 := by
  unfold Multiset.esymm
  have h1 : ∀ s ∈ (l.powersetCard 2).map Multiset.prod, ‖s‖ ≤ C ^ 2 := by
    intro s hs
    obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.1 hs
    obtain ⟨h2, h3⟩ := Multiset.mem_powersetCard.1 ht
    obtain ⟨x, y, rfl⟩ := Multiset.card_eq_two.1 h3
    have hx := h x (Multiset.mem_of_le h2 (by simp))
    have hy := h y (Multiset.mem_of_le h2 (by simp))
    simp only [Multiset.insert_eq_cons, Multiset.prod_cons, Multiset.prod_singleton, norm_mul]
    calc ‖x‖ * ‖y‖ ≤ C * C := mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx)
      _ = C ^ 2 := (sq C).symm
  have h4 : ∀ (m : Multiset ℂ) (B : ℝ), (∀ s ∈ m, ‖s‖ ≤ B) → ‖m.sum‖ ≤ m.card * B := by
    intro m B
    induction m using Multiset.induction_on with
    | empty => simp
    | cons a m ih =>
      intro hm
      rw [Multiset.sum_cons, Multiset.card_cons]
      have := ih fun s hs => hm s (Multiset.mem_cons_of_mem hs)
      have h5 := hm a (Multiset.mem_cons_self a m)
      push_cast
      linarith [norm_add_le a m.sum]
  have := h4 _ _ h1
  rwa [Multiset.card_map, Multiset.card_powersetCard] at this

end GeneralLinearForms.GodementJacquet.EigenfunctionDerivativeBound
