import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Derivations.Commutators

open Complex Matrix Filter Topology
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing
namespace Q
variable {K₀ : IntermediateField ℚ ℂ} {n n' g l : ℕ} {Φ : Raw K₀ n g} {S : Set (Fin n → ℂ)} {Z : Lin n g} {c : Fin g → ℕ}

structure Val (Φ : Raw K₀ n g) (S : Set (Fin n → ℂ)) (O : Set ℂ) (r : Fin n' → Fin n) (A : Subring (Tot Φ S → ℂ)) (X : Dat A n' g Φ.ι) : Prop where
  L_eq : X.L.map A.subtype = Subring.closure ({f | ∃ c ∈ O, f = fun _ => c} ∪ {f | ∃ h ∈ Φ.Reg, f = fun w => h w.1.1})
  val : ∀ w : Tot Φ S, (∀ i j, (X.u i j).1 w = Φ.Ψ j w.1.2 w.1.1 0 / Φ.Ψ i w.1.2 w.1.1 0) ∧
    (∀ i k, (X.ph i k).1 w = pd k (Φ.Ψ i w.1.2 w.1.1) 0 / Φ.Ψ i w.1.2 w.1.1 0) ∧ (∀ ν, (X.y ν).1 w = Φ.y w.1.1 (r ν)) ∧
    (∀ s f, (X.d s f).1 w = deriv (fun t : ℂ => tot Φ f.1 (w.1.1, w.1.2 + (t / (2 * Real.pi * I)) • (Φ.per w.1.1)⁻¹ *ᵥ Pi.single s 1)) 0) ∧
    ∀ ν, (∀ f, (X.D ν f).1 w = partialDerivAt (r ν) (fun ξ => tot Φ f.1 (Φ.sec w.1.1 ξ, w.1.2)) 0) ∧
      ∀ i j, partialDerivAt (r ν) (fun ξ => Φ.per (Φ.sec w.1.1 ξ) i j) 0 = ∑ s, (X.c ν i s).1 w * Φ.per w.1.1 s j

variable (hB : BrgRow) (hZ : Std Φ Z c) (h : Φ.Fam l) (hS : S ⊆ Φ.T) (O : Set ℂ) {r : Fin n' → Fin n} (hr : Function.Injective r) (hT : Fin n' → Φ.T ⊆ S)
include hB hZ h hS hr hT
theorem src : ∃ X : Dat (AmbientFunctionRing Φ S) n' g Φ.ι, Gen1 X ∧ X.Rules ∧ Val Φ S O r (AmbientFunctionRing Φ S) X := by
  have h' : LG.Std Φ K₀ l := ⟨h, le_rfl, hZ.fin⟩
  choose d hd d1 d2 using exists_d h hS
  choose D hD D1 D2 using fun ν => exists_D h hS (hT ν) (r ν)
  choose C hC using fun ν => h.conn (r ν)
  let rg : Φ.Reg → AmbientFunctionRing Φ S := fun a => bs hS a.1 (analyticOnNhd_of_regular h' a)
  let s : Set (Tot Φ S → ℂ) := {f | ∃ c ∈ O, f = fun _ => c} ∪ {f | ∃ h ∈ Φ.Reg, f = fun w => h w.1.1}
  let L : Subring (AmbientFunctionRing Φ S) := Subring.closure ((AmbientFunctionRing Φ S).subtype ⁻¹' s)
  have rL : ∀ a, rg a ∈ L := fun a => Subring.subset_closure (.inr ⟨a.1, a.2, rfl⟩)
  have gs : ∀ x ∈ (AmbientFunctionRing Φ S).subtype ⁻¹' s, (∃ c, x = cs c) ∨ ∃ a, x = rg a := by
    rintro x (⟨c, -, e⟩ | ⟨a, ha, e⟩)
    exacts [.inl ⟨c, Subtype.ext e⟩, .inr ⟨⟨a, ha⟩, Subtype.ext e⟩]
  let F : Φ.ι → AmbientFunctionRing Φ S := fun i => res (fun w => Φ.Ψ i w.2 w.1 0) fun w hw => analyticAt_psi_at_origin h (hS hw.1) i
  have eF : ∀ i w, ev w (F i) = Φ.Ψ i w.1.2 w.1.1 0 := fun _ _ => rfl
  have uF : ∀ i, IsUnit (F i) := fun i => unit_of fun w => w.2.2 i
  choose Fi hFi using fun i => (uF i).exists_right_inv
  have eFi : ∀ i w, ev w (Fi i) = (Φ.Ψ i w.1.2 w.1.1 0)⁻¹ := fun i w => eq_inv_of_mul_eq_one_right (by rw [← eF, ← map_mul, hFi, map_one])
  let F1 := fun i k => d (zi k) (F i) - om h hS (wi k) * F i
  have e1 : ∀ i k w, ev w (F1 i k) = pd k (Φ.Ψ i w.1.2 w.1.1) 0 := fun i k w => by
    rw [map_sub, map_mul, d2 _ _ (fun w => Φ.Ψ i w.2 w.1 0) (eF i), dz0 h (hS w.2.1), eval_periodCoordinate, ← η_eq, eF, add_sub_cancel_left]
  let F2 := fun i k m => d (zi k) (F1 i m) - om h hS (wi k) * F1 i m
  have e2 : ∀ i k m w, ev w (F2 i k m) = pd k (pd m (Φ.Ψ i w.1.2 w.1.1)) 0 := fun i k m w => by
    rw [map_sub, map_mul, d2 _ _ (fun w => pd m (Φ.Ψ i w.2 w.1) 0) (e1 i m), dz1 h (hS w.2.1), eval_periodCoordinate, ← η_eq, e1, add_sub_cancel_left]
  let u := fun i j => Fi i * F j
  let ph := fun i k => Fi i * F1 i k
  have Fp : ∀ i k, F i * ph i k = F1 i k := fun i k => by rw [← mul_assoc, hFi, one_mul]
  let X : Dat (AmbientFunctionRing Φ S) n' g Φ.ι := ⟨L, chB L u, fun t => chG (chB L u t) ph t, u, ph, d, D, fun ν a b => rg (C ν a b), fun ν => yR h hS (r ν)⟩
  have Db : ∀ ν G a w, ev w (D ν (bs hS G a)) = partialDerivAt (r ν) (fun ξ => G (Φ.sec w.1.1 ξ)) 0 := fun ν G a => D2 ν _ (fun w => G w.1) fun _ => rfl
  have Dp : ∀ ν a b, D ν (pR h hS a b) = ∑ t, X.c ν a t * pR h hS t b := fun ν a b => ev_ext fun w => by
    rw [pR, Db, hC ν _ (hS w.2.1), map_sum]; rfl
  have Dy : ∀ ν μ, D ν (yR h hS μ) = if r ν = μ then 1 else 0 := fun ν μ => ev_ext fun w => by
    refine (Db ν (fun τ => Φ.y τ μ) (fun τ a => analyticAt_pi_iff.1 (h.chart.1 τ a) μ) w).trans ?_
    rw [y_D h (hS w.2.1)]; split_ifs <;> rfl
  have a : Gen1 X := fun _ => ⟨rfl, rfl⟩
  refine ⟨X, a, Src.rules (F := F) (F2 := F2) (ω := om h hS) (hf := cs (1 / 2)) ⟨a, ⟨Φ.o⟩, derivations_commutation_relations h hS hd hD Dp (fun _ _ _ _ => fibreDerivation_baseFunction_eq_zero hS hd _ _ (analyticOnNhd_of_regular h' _)) Dy,
    ⟨fun t x hx => ?_, fun ν => ⟨stab _ le_rfl fun x hx => ?_, fun _ _ => rL _, rL ⟨_, Algebra.subset_adjoin (.inr (.inr ⟨r ν, rfl⟩))⟩,
      fun μ => (Dy ν _).trans (by simp only [hr.eq_iff])⟩⟩, uF, ev_ext fun w => add_halves (1 : ℂ), fun i j => by rw [← mul_assoc, hFi, one_mul],
    fibreDerivation_periodCoordinate h hS hd, fun ν => baseDerivation_periodCoordinate h hS hD (Dp ν), fun i k => ?_, fun i k => ev_ext fun w => ?_, fun i k m => ?_, fun k i j => ?_, fun k m i => ?_, fun ν => ?_,
    fun ν => symp h hS (fun ν => (hD ν).cs) (Dp ν)⟩, ?_, fun w => ⟨fun i j => ?_, fun i k => ?_, fun _ => rfl, fun t f => d1 t f w,
      fun ν => ⟨fun f => D1 ν f w, hC ν _ (hS w.2.1)⟩⟩⟩
  · show d t x = 0
    induction hx using Subring.closure_induction with
    | mem x hx => obtain ⟨c, rfl⟩ | ⟨a, rfl⟩ := gs x hx; exacts [(hd t).cs c, fibreDerivation_baseFunction_eq_zero hS hd _ _ (analyticOnNhd_of_regular h' _)]
    | zero => simp
    | one => simp
    | add x y _ _ a b => simp [a, b]
    | neg x _ a => simp [a]
    | mul x y _ _ a b => simp [a, b]
  · obtain ⟨c, rfl⟩ | ⟨a, rfl⟩ := gs x hx
    · exact ((hD ν).cs c).symm ▸ zero_mem _
    · obtain ⟨b, hb, e⟩ := reg_D hB h' a (r ν)
      exact (show rg ⟨b, hb⟩ = D ν (rg a) from ev_ext fun w => ((Db _ _ (analyticOnNhd_of_regular h' a) w).trans (e _ (hS w.2.1))).symm) ▸ rL _
  · show d _ _ = F i * (ph i k + _)
    rw [mul_add, Fp]; ring
  · show ev w (d _ _) = _
    rw [d2 _ _ (fun w => Φ.Ψ i w.2 w.1 0) (eF i), dw0 h (hS w.2.1), map_neg, map_mul, eval_periodCoordinate, ← P_eq, eF]
  · show d _ (F i * ph i m) = _ * (F i * ph i m) + _
    rw [Fp]; ring
  · obtain ⟨b, e⟩ := exists_wronskian_eq_sum_mul h k i j
    refine ⟨fun p => ⟨_, rL (b p)⟩, ev_ext fun w => ?_⟩
    show ev w (F i * ph i k * _ - _ * (F j * ph j k)) = _
    simp only [Fp, map_sub, map_mul, map_sum, e1, eF]
    exact e _ (hS w.2.1) _
  · obtain ⟨b, e⟩ := psi_hs h k m i
    refine ⟨fun p => ⟨_, rL (b p)⟩, ev_ext fun w => ?_⟩
    show ev w (_ - F i * ph i k * (F i * ph i m)) = _
    simp only [Fp, map_sub, map_mul, map_sum, e1, e2, eF]
    exact e _ (hS w.2.1) _
  · obtain ⟨α, b, e⟩ := exists_heat_equation_coefficients hZ h (r ν)
    refine ⟨fun p => ⟨_, rL (α p)⟩, ⟨_, rL b⟩, fun i => ev_ext fun w => ?_⟩
    show ev w (D _ _) = _
    simp only [D2 _ _ (fun w => Φ.Ψ i w.2 w.1 0) (eF i), map_add, map_mul, map_sum, e2, eF]
    exact e _ (hS w.2.1) _ _
  · rw [RingHom.map_closure, Set.image_preimage_eq_of_subset]
    rintro x (⟨c, -, e⟩ | ⟨a, ha, e⟩)
    exacts [⟨cs c, e.symm⟩, ⟨rg ⟨a, ha⟩, e.symm⟩]
  · show ev w (Fi i * F j) = _
    rw [map_mul, eFi, eF, div_eq_inv_mul]
  · show ev w (Fi i * F1 i k) = _
    rw [map_mul, eFi, e1, div_eq_inv_mul]

theorem der : (∃ A X, Model Φ S O r A X) ∧ ∀ A X, Model Φ S O r A X → X.Rules := by
  obtain ⟨Y, a, b, V⟩ := src hB hZ h hS O hr hT
  constructor
  · have le : (Y.G Set.univ).map (AmbientFunctionRing Φ S).subtype ≤ AmbientFunctionRing Φ S := by rintro _ ⟨x, -, rfl⟩; exact x.2
    obtain ⟨X, e, E⟩ := exists_emb (Subring.inclusion_injective le) a b (by
      ext x
      exact ⟨fun ⟨⟨_, y, hy, rfl⟩, e⟩ => e ▸ hy, fun hx => ⟨⟨_, x, hx, rfl⟩, rfl⟩⟩)
    refine ⟨_, X, e, by rw [← V.L_eq, ← E.L, Subring.map_map]; rfl, fun w => ?_⟩
    obtain ⟨v1, v2, v3, v4, v5⟩ := V.val w
    simp only [← E.u, ← E.ph, ← E.y, ← E.c] at v1 v2 v3 v5
    exact ⟨v1, v2, v3, fun s f => (E.d s f ▸ v4 s _ :), fun ν => ⟨fun f => (E.D ν f ▸ (v5 ν).1 _ :), (v5 ν).2⟩⟩
  · intro A X M
    have u : ∀ i j, (X.u i j).1 = (Y.u i j).1 := fun i j => funext fun w => ((M.val w).1 i j).trans ((V.val w).1 i j).symm
    have ph : ∀ i j, (X.ph i j).1 = (Y.ph i j).1 := fun i j => funext fun w => ((M.val w).2.1 i j).trans ((V.val w).2.1 i j).symm
    have L := M.L_eq.trans V.L_eq.symm
    have le : A ≤ AmbientFunctionRing Φ S := fun f hf => by
      have : X.G Set.univ ≤ (AmbientFunctionRing Φ S).comap A.subtype := by
        rw [(M.gen.1 _).2, (M.gen.1 _).1]
        refine Subring.closure_le.2 (Set.union_subset (Subring.closure_le.2 (Set.union_subset (fun x hx => ?_) ?_)) ?_)
        · obtain ⟨y, -, e⟩ := L.le ⟨x, hx, rfl⟩
          exact (e ▸ y.2 : A.subtype x ∈ AmbientFunctionRing Φ S)
        · rintro _ ⟨i, -, j, rfl⟩; exact (u i j ▸ (Y.u i j).2 : (X.u i j).1 ∈ AmbientFunctionRing Φ S)
        · rintro _ ⟨i, -, j, rfl⟩; exact (ph i j ▸ (Y.ph i j).2 : (X.ph i j).1 ∈ AmbientFunctionRing Φ S)
      exact this (M.gen.2.ge (Subring.mem_top (⟨f, hf⟩ : A)))
    refine Emb.rules (j := Subring.inclusion le) ⟨Subring.inclusion_injective le, ?_, fun i j => Subtype.ext (u i j), fun i j => Subtype.ext (ph i j),
      fun s x => ev_ext fun w => ((M.val w).2.2.2.1 s x).trans ((V.val w).2.2.2.1 s (Subring.inclusion le x)).symm,
      fun s x => ev_ext fun w => (((M.val w).2.2.2.2 s).1 x).trans (((V.val w).2.2.2.2 s).1 (Subring.inclusion le x)).symm, fun ν s t => ev_ext fun w => ?_,
      fun ν => ev_ext fun w => ((M.val w).2.2.1 ν).trans ((V.val w).2.2.1 ν).symm⟩ M.gen.1 a b
    · ext x
      rw [mem_of (AmbientFunctionRing Φ S).subtype_injective L.symm]
      exact ⟨fun ⟨y, hy, e⟩ => ⟨y, hy, e ▸ rfl⟩, fun ⟨y, hy, e⟩ => ⟨y, hy, Subtype.ext e⟩⟩
    · exact congrFun (vecMul_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (per_det h (hS w.2.1)).isUnit)
        (a₁ := fun t => (X.c ν s t).1 w) (a₂ := fun t => (Y.c ν s t).1 w)
        (funext fun j => (((M.val w).2.2.2.2 ν).2 s j).symm.trans (((V.val w).2.2.2.2 ν).2 s j))) t
end Q

theorem derRow_of (hB : BrgRow) : DerRow := fun _ _ _ _ _ _ _ _ hZ h O =>
  have a := Q.der hB hZ h le_rfl O Function.injective_id fun _ => le_rfl
  ⟨a.1, a.2, fun _ hz => Q.der hB hZ h (Set.singleton_subset_iff.2 hz) O (fun i => i.elim0) fun i => i.elim0⟩

end MumfordTateTateForms.LG.LevelRing
