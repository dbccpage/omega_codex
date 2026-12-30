import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.Coboundary.ProcyclicOpenIntersection
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.Main

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights
noncomputable section
variable (p : ℕ) [hp : Fact p.Prime]

theorem surfaceForm_eq_neg_swap {F : Type} [Group F] {V : Subgroup F} {g : ℕ} (a b : Fin g → V)
    (l m : F → ℤ_[p]) : om p a b l m = - om p a b m l := by
  unfold om
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem padicHom_map_pow {F : Type} [Group F] [TopologicalSpace F] {V : Subgroup F} {ℓ : F → ℤ_[p]}
    (hℓ : IsHom p V ℓ) {x : F} (hx : x ∈ V) (n : ℕ) : ℓ (x ^ n) = n * ℓ x := by
  induction n with
  | zero => simp [padicHom_map_one p hℓ]
  | succ n ih => rw [pow_succ, hℓ.2 _ (V.pow_mem hx n) _ hx, ih]; push_cast; ring

theorem inv_mul_mul_mem_iff_of_normal {F : Type} [Group F] {W : Subgroup F} (hW : W.Normal) (s x : F) :
    s⁻¹ * x * s ∈ W ↔ x ∈ W := by
  constructor
  · intro h
    have := hW.conj_mem _ h s
    simpa [mul_assoc] using this
  · intro h
    have := hW.conj_mem _ h s⁻¹
    simpa using this

theorem padicPairingVanishing_holds : coboundaryPadicIntLemma p := by
  intro F _ _ _ _ _ _ g a b k c H i j V hV hCV g' a' b' hS' t N hz ℓ hℓ hdual
  obtain ⟨hP, hS, -, -, hOrth⟩ := H
  classical
  have hVc : IsClosed (V : Set F) := V.isClosed_of_isOpen hV
  have : Finite (F ⧸ V) := V.quotient_finite_of_isOpen hV
  have : V.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hWo : IsOpen (V.normalCore : Set F) :=
    Subgroup.isOpen_of_isClosed_of_finiteIndex _ (V.normalCore_isClosed hVc)
  set W := V.normalCore with hWdef
  have hWn : W.Normal := Subgroup.normalCore_normal V
  have hWV : W ≤ V := V.normalCore_le
  have : Finite (F ⧸ W) := W.quotient_finite_of_isOpen hWo
  have : W.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨gw, aw, bw, hSW⟩ := AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.Final.schreierSurfaceProP_holds p F hP ⟨g, a, b, hS⟩ W hWo
  have hOW := hOrth W hWn hWo gw aw bw hSW
  have hK0 : 0 < W.index := Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
  have hex : ∀ x : F, ∃ n, 0 < n ∧ x ^ n ∈ W := fun x => ⟨W.index, hK0, Subgroup.pow_index_mem W x⟩
  set n := Nat.find (hex (c i)) with hndef
  obtain ⟨hn0, hnW⟩ := Nat.find_spec (hex (c i))
  have hnmin : ∀ m : ℕ, 0 < m → m < n → c i ^ m ∉ W := fun m hm hlt hmW =>
    Nat.find_min (hex (c i)) hlt ⟨hm, hmW⟩
  have hliftI : IsLift W (c i) (c i ^ n) :=
    ⟨1, by rw [one_mul, inv_one, mul_one]; exact cyc_pow_eq_cyc_inf hWo hn0 hnW hnmin⟩
  obtain ⟨ℓW, hℓW, hdW⟩ := exists_surfaceForm_eq_eval p hSW hnW
  set e0 := Nat.find (hex (c j)) with hyp386
  obtain ⟨he0, he0W⟩ := Nat.find_spec (hex (c j))
  have he0min : ∀ m : ℕ, 0 < m → m < e0 → c j ^ m ∉ W := fun m hm hlt hmW =>
    Nat.find_min (hex (c j)) hlt ⟨hm, hmW⟩
  have hconjpow : ∀ (s : F) (m : ℕ), (s⁻¹ * c j * s) ^ m = s⁻¹ * c j ^ m * s := fun s m => by
    have := conj_pow (a := s⁻¹) (b := c j) (i := m)
    rwa [inv_inv] at this
  have hliftJ : ∀ s : F, IsLift W (c j) ((s⁻¹ * c j * s) ^ e0) := by
    intro s
    refine ⟨s⁻¹, ?_⟩
    rw [inv_inv]
    refine cyc_pow_eq_cyc_inf hWo he0 ?_ ?_
    · rw [hconjpow, inv_mul_mul_mem_iff_of_normal hWn]; exact he0W
    · intro m hm hlt hmW
      rw [hconjpow, inv_mul_mul_mem_iff_of_normal hWn] at hmW
      exact he0min m hm hlt hmW
  set K := W.index with hKdef
  set z := t⁻¹ * c j ^ N * t with hzdef
  have hzK : z ^ K = t⁻¹ * c j ^ (N * K) * t := by
    rw [hzdef, ← hconjpow, ← hconjpow, pow_mul]
  have hwW : z ^ K ∈ W := Subgroup.pow_index_mem W z
  have hvan : ∀ s : F, ℓW (s⁻¹ * z ^ K * s) = 0 := by
    intro s
    have hcW : c j ^ (N * K) ∈ W := by
      rw [hzK, inv_mul_mul_mem_iff_of_normal hWn] at hwW; exact hwW
    obtain ⟨r, hr⟩ := dvd_of_pow_mem_of_minimal he0 he0min hcW he0W
    have e2 : s⁻¹ * z ^ K * s = (((t * s)⁻¹ * c j * (t * s)) ^ e0) ^ r := by
      rw [← pow_mul, hconjpow, ← hr, hzK]; group
    have hyW : ((t * s)⁻¹ * c j * (t * s)) ^ e0 ∈ W := by
      rw [hconjpow, inv_mul_mul_mem_iff_of_normal hWn]; exact he0W
    rw [e2, padicHom_map_pow p hℓW hyW, hOW i j _ _ hliftI (hliftJ (t * s)) ℓW hℓW hdW, mul_zero]
  obtain ⟨_⟩ := nonempty_fintype_quotient_subgroupOf (U := V) hWo
  have hwV : z ^ K ∈ V := hWV hwW
  have hcor : homCorestriction p V W ℓW (z ^ K) = 0 := by
    rw [show z ^ K = ((⟨z ^ K, hwV⟩ : V) : F) from rfl, homCorestriction_apply]
    apply Finset.sum_eq_zero
    intro q _
    have hq : (⟨z ^ K, hwV⟩ : V)⁻¹ • q = q := by
      conv_lhs => rw [← QuotientGroup.out_eq' q]
      rw [smul_mk_subgroupOf]
      conv_rhs => rw [← QuotientGroup.out_eq' q]
      apply QuotientGroup.eq.mpr
      rw [Subgroup.mem_subgroupOf]
      simp only [mul_inv_rev, inv_inv, Subgroup.coe_mul, Subgroup.coe_inv]
      have := (inv_mul_mul_mem_iff_of_normal hWn ((q.out : V) : F) (z ^ K)).mpr hwW
      simpa [mul_assoc] using this
    rw [hq]
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    exact hvan _
  obtain ⟨ε, hε⟩ := intersectionProjectionFormula_holds p F hP V W hV hWo hWV g' gw a' b' aw bw hS' hSW
  have hzV : z ∈ V := hz
  have hℓk : IsHom p V (fun x => (K : ℤ_[p]) * ℓ x) :=
    ⟨continuousOn_const.mul hℓ.1, fun x hx y hy => by simp only [hℓ.2 x hx y hy]; ring⟩
  have hdk : ∀ L, IsHom p V L → om p a' b' (fun x => (K : ℤ_[p]) * ℓ x) L = L (z ^ K) := by
    intro L hL
    rw [AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.H2.surfaceForm_smul_left, hdual L hL, padicHom_map_pow p hL hzV]
  have e := hε _ ℓW hℓk hℓW
  rw [hdk _ (homCorestriction_isHom p hWo hℓW), hcor, mul_zero, surfaceForm_eq_neg_swap, hdW _ (padicHom_restrict_of_le p hWV hℓk)] at e
  have hciV : c i ∈ V := hCV (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _))
  rw [padicHom_map_pow p hℓ hciV, neg_eq_zero] at e
  have hK : (K : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hK0.ne'
  have hn : (n : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
  have h0 : ℓ (c i) = 0 := by
    rcases mul_eq_zero.mp e with h | h
    · exact absurd h hK
    · rcases mul_eq_zero.mp h with h' | h'
      · exact absurd h' hn
      · exact h'
  exact padicHom_eq_zero_on_cyc p hℓ hCV h0

end
end AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
