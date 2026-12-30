import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerUnfolding.KernelTranslate
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.Cv.WhittakerUnfolding
open B2
variable {ka K Om : Type} [Field ka] [Field K] [Algebra ka K] [Field Om] {k : ℕ} {F : AdditiveCharacterFrame ka K Om}
theorem divisorTuple_degree_add (a b : Fin (k + 1) → B.HDiv ka K) : de (a + b) = de a + de b := by simp [de, deg_add, mul_add, Finset.sum_add_distrib]
theorem de_sg_eq_dl_mul_deg (V : P ka K) (μ : Fin (k + 1) → ℤ) : de (sg V μ) = dl μ * V.deg := by simp [de, dl, sg, deg_single, Finset.sum_mul, mul_assoc]
theorem sat_comm (A A' : Sat ka K Om) : A.mul A' = A'.mul A := funext fun V => by
  simp only [Sat.mul]; rw [Multiset.bind_map_comm]; simp only [mul_comm]
theorem sat_inv (A A' : Sat ka K Om) : (A.mul A').inv = A'.inv.mul A.inv := funext fun V => by
  rw [sat_comm]; simp [Sat.mul, Sat.inv, Multiset.map_bind, Multiset.bind_map, mul_comm]
theorem snoc_pos {A : Multiset Om} {s : (Fin (k + 1) → ℤ) → Om} (hs : SymmetricFunctionAlgebra.IsSch A s) {μ : Fin k → ℤ} (h : s (Fin.snoc μ 0) ≠ 0) : 0 ≤ μ := fun i => by
  simpa using not_not.1 (mt (hs.2.1 _) h) (Fin.le_last i.castSucc)
theorem torusExponent_eq_of_kernel_ne_zero (hF : F.IsAdmissibleAdditiveCharacterFrame) {a b : Fin (k + 1) → B.HDiv ka K} {κ} (h : Kap F (tp F.pi b) κ) (h0 : κ (tp F.pi a) ≠ 0) {z} (hz : z ∈ F.T) (i) : a i z = b i z := by
  obtain ⟨n, u, hn, hS, hv, e⟩ := h.2.2.2.2 _ h0
  have e := congrFun e z
  simp only [on, if_pos hz] at e
  refine congrFun ((unV hF z).torus (hn.2 z) ?_ e) i
  rcases Finset.mem_insert.1 hz with rfl | h
  exacts [mem_Kg_of_iwahori (unV hF _) hv, hS z h]
theorem side (e1 : EulerProductLogDerivative₂) (e2 : EulerProductRankinSelbergExpansion) (hF : F.IsAdmissibleAdditiveCharacterFrame) {x} (hx : x ∉ F.T) {a₀ : Fin (k + 1) → B.HDiv ka K} {κ} (hκ : Kap F (tp F.pi a₀) κ)
    (J : (Fin (k + 1) → B.HDiv ka K) ≃+ (Fin (k + 1) → B.HDiv ka K)) (j : (Fin (k + 1) → ℤ) → Fin (k + 1) → ℤ) (j1 : ∀ V μ, J (sg V μ) = sg V (j μ))
    (j2 : ∀ a V, (∀ i, J a i V = 0) ↔ ∀ i, a i V = 0) (j3 : ∀ μ, dl (j μ) = dl μ) (d e : ℤ) (j4 : ∀ a, hd (a₀ + J a) (k + 1) = d ↔ hd a (k + 1) = e)
    {w A : Sat ka K Om} {s : P ka K → (Fin (k + 2) → ℤ) → Om} {s' : P ka K → (Fin (k + 1) → ℤ) → Om} (hs : ∀ V ∉ F.T, (w V).card = k + 2 ∧ 0 ∉ w V ∧ SymmetricFunctionAlgebra.IsSch (w V) (s V)) (hs' : ∀ V ∉ insert x F.T, (A V).card = k + 1 ∧ 0 ∉ A V ∧ SymmetricFunctionAlgebra.IsSch (A V) (s' V))
    {B} (hB : (w.mul A).IsPartialLFunction₄ (pl (insert x F.T)) B 0) {Ω W : Fam ka K (k + 1) → Om}
    (hΩ : ∀ V ∉ F.T, ∀ g μ, IsAdelicFamily g → g V = tp F.pi a₀ V → Ω (g * Pi.mulSingle V (Lo.pw (F.pi V) (j μ))) = (F.sq ^ V.deg) ^ (-(dl μ + ∑ i, μ i)) * s V (Fin.snoc μ 0) * Ω g)
    (hW : ∀ V ∉ insert x F.T, ∀ g μ, IsAdelicFamily g → g V = tp F.pi a₀ V → W (g * Pi.mulSingle V (Lo.pw (F.pi V) (j μ))) = (F.sq ^ V.deg) ^ (-dl μ) * s' V μ * W g)
    (G : (Fin (k + 1) → PadicSections.B.HDiv ka K) → Om) (hG : ∀ a, hd a (k + 1) = d → G a = κ (tp F.pi a) * Ω (tp F.pi a) * W (tp F.pi a)) (hf : {a | hd a (k + 1) = d ∧ G a ≠ 0}.Finite) :
    F.sq ^ e * ∑ᶠ (a) (_ : hd a (k + 1) = d), (Nat.card ka : Om) ^ de a * G a = (Nat.card ka : Om) ^ de a₀ * κ (tp F.pi a₀) * Ω (tp F.pi a₀) * ∑ᶠ m : ℕ, EulerPolynomialCoeff B (e - m * x.deg) *
      ∑ᶠ (μ : Fin (k + 1) → ℤ) (_ : 0 ≤ μ ∧ ∑ i, μ i = m), s x (Fin.snoc μ 0) * (F.sq ^ x.deg) ^ dl μ * W (tp F.pi a₀ * Pi.mulSingle x (Lo.pw (F.pi x) (j μ))) := by
  have s0 := sq_ne hF
  let Φ : (Fin (k + 1) → PadicSections.B.HDiv ka K) → Om := fun a => F.sq ^ hd a (k + 1) * ((Nat.card ka : Om) ^ de (a₀ + J a) *
    (κ (tp F.pi (a₀ + J a)) * Ω (tp F.pi (a₀ + J a)) * W (tp F.pi (a₀ + J a))))
  have hV0 : ∀ (a : Fin (k + 1) → PadicSections.B.HDiv ka K) V, (∀ i, a i V = 0) → tp F.pi (a₀ + J a) V = tp F.pi a₀ V := fun a V h => by
    simp [tp, (j2 a V).2 h]
  have st : ∀ V ∉ F.T, ∀ a μ, (∀ i, a i V = 0) → Φ (a + sg V μ) = F.sq ^ hd a (k + 1) * (Nat.card ka : Om) ^ de (a₀ + J a) * κ (tp F.pi (a₀ + J a)) * Ω (tp F.pi (a₀ + J a)) *
      (s V (Fin.snoc μ 0) * (F.sq ^ V.deg) ^ dl μ * W (tp F.pi (a₀ + J a) * Pi.mulSingle V (Lo.pw (F.pi V) (j μ)))) := fun V hV a μ h => by
    have r0 : F.sq ^ V.deg ≠ 0 := pow_ne_zero _ s0
    have p1 : ∀ m : ℤ, F.sq ^ (m * V.deg) = (F.sq ^ V.deg) ^ m := fun m => by rw [mul_comm, _root_.zpow_mul, zpow_natCast]
    have kk : κ (tp F.pi (a₀ + J a) * Pi.mulSingle V (Lo.pw (F.pi V) (j μ))) = κ (tp F.pi (a₀ + J a)) := kap_congr hκ fun z hz => by
      rw [Pi.mul_apply, Pi.mulSingle_eq_of_ne (fun e : z = V => hV (e ▸ hz)), mul_one]
    simp only [Φ, map_add, j1, ← add_assoc, partial_divisor_sum_add]
    rw [torus_family_add, tp_sg_eq_mulSingle, divisorTuple_degree_add (_ + _), de_sg_eq_dl_mul_deg, hd_sg_eq_sum_mul_deg, j3, kk, hΩ V hV _ _ (isAdelicFamily_tp_of_units _ _) (hV0 a V h), ← hF.2.2.2.2.2.2.2.1, zpow_add₀ s0, zpow_add₀ (pow_ne_zero _ s0),
      p1, sq, mul_zpow, mul_zpow, p1, _root_.zpow_neg, zpow_add₀ r0]
    field_simp
  have z0 : hd (0 : Fin (k + 1) → PadicSections.B.HDiv ka K) (k + 1) = 0 := by simp [hd_eq_sum_deg, PadicSections.B.HDiv.deg]
  have sx := fun μ => st x hx 0 μ fun _ => rfl
  simp only [zero_add, map_zero, add_zero, z0, zpow_zero, one_mul] at sx
  have nT : ∀ V ∉ insert x F.T, V ∉ F.T := fun V hV h => hV (Finset.mem_insert_of_mem h)
  let E := J.toEquiv.trans (Equiv.addLeft a₀)
  have := euler (insert x F.T) x (Finset.mem_insert_self _ _) Φ (fun V μ => s V (Fin.snoc μ 0) * s' V μ)
    (fun V hV => by
      have : (Fin.snoc (0 : Fin (k + 1) → ℤ) 0 : Fin (k + 2) → ℤ) = 0 := by funext i; induction i using Fin.lastCases <;> simp
      rw [this, (hs V (nT V hV)).2.2.1, (hs' V hV).2.2.1, one_mul])
    (fun V hV μ h => snoc_pos (hs V (nT V hV)).2.2 (left_ne_zero_of_mul h))
    (fun V hV a μ h => by
      have r0 : F.sq ^ V.deg ≠ 0 := pow_ne_zero _ s0
      rw [st V (nT V hV) a μ h, hW V hV _ _ (isAdelicFamily_tp_of_units _ _) (hV0 a V h), _root_.zpow_neg]
      simp only [Φ]; field_simp)
    (fun a h z hz hzx => (j2 a z).1 fun i => by
      have := torusExponent_eq_of_kernel_ne_zero hF hκ (left_ne_zero_of_mul (left_ne_zero_of_mul (right_ne_zero_of_mul (right_ne_zero_of_mul h)))) ((Finset.mem_insert.1 hz).resolve_left hzx) i
      simpa using this)
    (fun μ h => snoc_pos (hs x hx).2.2 (left_ne_zero_of_mul (left_ne_zero_of_mul (right_ne_zero_of_mul (sx μ ▸ h))))) e
    ((hf.preimage E.injective.injOn).subset fun a ha => ⟨(j4 a).2 ha.1, by
      change G (a₀ + J a) ≠ 0
      rw [hG _ ((j4 a).2 ha.1)]; exact right_ne_zero_of_mul (right_ne_zero_of_mul ha.2)⟩) B
    (fun m => by
      rw [← LS_eq_Lc_of_isL e1 hF.1 hB, ← e2 ka K Om _ _ _ _ (k + 1) hF.1 1 _ w A s s' m fun V hV =>
        ⟨(hs V (nT V hV)).1, (hs' V hV).1, (hs V (nT V hV)).2.1, (hs' V hV).2.1, (hs V (nT V hV)).2.2, (hs' V hV).2.2⟩]
      simp only [Fin.append_right_eq_snoc, Pi.zero_apply])
  rw [← finsum_comp_equiv E, mul_finsum, mul_finsum]
  refine Eq.trans (finsum_congr fun a => ?_) (this.trans (finsum_congr fun m => ?_))
  · change _ * ∑ᶠ (_ : hd (a₀ + J a) (k + 1) = d), _ ^ de (a₀ + J a) * G (a₀ + J a) = _
    simp only [finsum_eq_if, j4]
    split_ifs with h
    · rw [hG _ ((j4 a).2 h), ← h]
    · simp
  · rw [mul_left_comm, mul_finsum _ (_ * Ω _)]
    congr 2; funext μ
    simp only [finsum_eq_if, sx]; split_ifs <;> simp
end PadicSections.G.FunctionFieldLanglands.Cv.WhittakerUnfolding
