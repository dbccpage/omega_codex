import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DecompositionGroup

open scoped NumberField Pointwise Matrix Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LarsenPink TensorProductLifting

namespace PadicHodge
variable {p : ℕ} [Fact p.Prime] {P : Ideal Zb} {j j' : Qb →+* Qp p} {n : ℕ} {k k' : Fld}
  {H : Subgroup (Γ p)}

noncomputable abbrev c1 (χ : Γ p → (Qp p)ˣ) : LRep p 1 := dgL fun _ => χ
noncomputable def pullbackCharacter₂ (j : Qb →+* Qp p) (χ : G → (Ol p)ˣ) (γ : Γ p) : (Qp p)ˣ :=
  Units.map (algebraMap (Ol p) (Ql p)).toMonoidHom (χ (res j γ))

theorem pullback_diagonal (j : Qb →+* Qp p) (a : Fin n → G → (Ol p)ˣ) :
    localPullbackRep j (dg a) = dgL fun l => pullbackCharacter₂ j (a l) := by
  funext γ; ext x y
  by_cases h : x = y <;> simp [localPullbackRep, gen, dg, dgL, pullbackCharacter₂, h]

theorem isLocalRep_diagonal_iff {χ : Fin n → Γ p → (Qp p)ˣ} : IsRepL H (dgL χ) ↔ IsOpen (H : Set (Γ p)) ∧
    ∀ l, (∀ a ∈ H, ∀ b ∈ H, χ l (a * b) = χ l a * χ l b) ∧
      ContinuousOn (fun g => (χ l g : Qp p)) H := by
  refine and_congr_right fun _ => ⟨fun h l => ⟨fun a ha b hb => Units.ext ?_, ?_⟩,
    fun h => ⟨fun a ha b hb => Units.ext ?_, ?_⟩⟩
  · simpa [dgL] using congrArg (fun u => u.val l l) (h.1 a ha b hb)
  · simpa [dgL, Function.comp_def] using (continuous_id.matrix_elem l l).comp_continuousOn h.2
  · simp [dgL, Matrix.diagonal_mul_diagonal, (h _).1 a ha b hb]
  · exact continuous_id.matrix_diagonal.comp_continuousOn (continuousOn_pi.2 fun l => (h l).2)

theorem HasHT.uniq {ρ : LRep p n} {γ M M'} (h : HasHT H ρ γ M) (h' : HasHT H ρ γ M') : M = M' :=
  Multiset.ext.2 fun i => (h i).trans (h' i).symm

theorem HasHT.card {ρ : LRep p n} {γ M} (h : HasHT H ρ γ M) (h' : IsHodgeTateLocal H ρ) : M.card = n := by
  obtain ⟨M', a, b⟩ := h'.2 γ
  rwa [h.uniq b]

theorem hasHT_of_epsL_zpow_twist (hL : T.HodgeTateDeRhamProperties p) {ρ τ : LRep p n} (c : ℤ)
    (e : ∀ g ∈ H, (τ g).val = ((epsL g ^ c : (Qp p)ˣ) : Qp p) • (ρ g).val) {γ M}
    (h : HasHT H ρ γ M) : HasHT H τ γ (M.map (· - c)) := fun i => by
  rw [(hL.twist n H ρ τ c e).2.2.2, ← h,
    ← Multiset.count_map_eq_count' (· - c) M sub_left_injective, add_sub_cancel_right]

theorem unr_tw (hL : T.HodgeTateDeRhamProperties p) {χ ψ : Γ p → (Qp p)ˣ} (a : IsRepL H (c1 χ)) (b : IsRepL H (c1 ψ))
    (e : ∀ g ∈ H, Deg g 0 0 → χ g = ψ g) : (Crys H (c1 ψ) → Crys H (c1 χ)) ∧
    (DeR H (c1 ψ) → DeR H (c1 χ)) ∧
    (IsHodgeTateLocal H (c1 ψ) → IsHodgeTateLocal H (c1 χ) ∧ ∀ γ M, HasHT H (c1 ψ) γ M → HasHT H (c1 χ) γ M) := by
  obtain ⟨o, a⟩ := isLocalRep_diagonal_iff.1 a
  obtain ⟨-, b⟩ := isLocalRep_diagonal_iff.1 b
  have r : IsRepL H (c1 fun g => χ g * (ψ g)⁻¹) := isLocalRep_diagonal_iff.2 ⟨o, fun l => ⟨fun x hx y hy => by
    rw [(a l).1 x hx y hy, (b l).1 x hx y hy, mul_inv, mul_mul_mul_comm], by
    simpa using (a l).2.fun_mul ((b l).2.fun_inv₀ fun x _ => (ψ x).ne_zero)⟩⟩
  obtain ⟨c, w⟩ := hL.unr 1 H _ r fun g hg d => Units.ext (by simp [dgL, e g hg d])
  have d := hL.cris_dR _ _ _ c
  obtain ⟨t1, t2, t3⟩ := hL.tens 1 1 H (c1 fun g => χ g * (ψ g)⁻¹) (c1 ψ) (c1 χ) fun g _ => by
    ext x y
    obtain rfl : x = y := Subsingleton.elim (α := Fin 1) x y
    simp [dgL]
  refine ⟨t1 c, t2 d, fun h => ⟨(t3 (hL.hodgeTateOfDeRham _ _ _ d) h).1, fun γ M m => ?_⟩⟩
  simpa using (t3 (hL.hodgeTateOfDeRham _ _ _ d) h).2 γ _ M (w γ) m

theorem ht_one {ρ : LRep p 1} (h : IsHodgeTateLocal H ρ) (γ) : ∃ a, HasHT H ρ γ {a} := by
  obtain ⟨M, a, b⟩ := h.2 γ
  obtain ⟨x, rfl⟩ := Multiset.card_eq_one.1 a
  exact ⟨x, b⟩

theorem crystalline_deRham_weights_diagonal_unramified_twist (hL : T.HodgeTateDeRhamProperties p) {χ ψ : Fin n → Γ p → (Qp p)ˣ} (a : IsRepL H (dgL χ))
    (b : IsRepL H (dgL ψ)) (e : ∀ l, ∀ g ∈ H, Deg g 0 0 → χ l g = ψ l g) :
    (Crys H (dgL ψ) → Crys H (dgL χ)) ∧ (DeR H (dgL ψ) → DeR H (dgL χ) ∧
      ∀ γ M, HasHT H (dgL ψ) γ M → HasHT H (dgL χ) γ M) := by
  have u := fun l => unr_tw hL (χ := χ l) (ψ := ψ l) (isLocalRep_diagonal_iff.2 ⟨a.1, fun _ => (isLocalRep_diagonal_iff.1 a).2 l⟩)
    (isLocalRep_diagonal_iff.2 ⟨a.1, fun _ => (isLocalRep_diagonal_iff.1 b).2 l⟩) (e l)
  obtain ⟨x1, x2, x3⟩ := hL.diag n H χ a.1
  obtain ⟨y1, y2, y3⟩ := hL.diag n H ψ a.1
  refine ⟨fun c => x1.2 fun l => (u l).1 (y1.1 c l),
    fun d => ⟨x2.2 fun l => (u l).2.1 (y2.1 d l), fun γ M m => ?_⟩⟩
  have t := fun l => hL.hodgeTateOfDeRham _ _ _ (y2.1 d l)
  choose w hw using fun l => ht_one (t l) γ
  rw [m.uniq (y3 γ w fun l => ⟨t l, hw l⟩)]
  exact x3 γ w fun l => ⟨((u l).2.2 (t l)).1, ((u l).2.2 (t l)).2 γ _ (hw l)⟩

theorem loc_of (a : LocalLiftingRing.At p k P) {ρ : Rep n (Ol p)}
    (h : ∀ j, Ind j P → IsRepL (localGaloisComap j k P) (localPullbackRep j ρ)) : Loc p k P ρ :=
  have ⟨j, hj⟩ := exists_ind a.2.1 a.2.2
  ⟨a.1, a.2.1, a.2.2, isRep_of hj (h j hj)⟩
theorem Loc.at {ρ : Rep n (Ol p)} (h : Loc p k P ρ) : LocalLiftingRing.At p k P := ⟨h.1, h.2.1, h.2.2.1⟩
theorem cris_mk (a : LocalLiftingRing.At p k P) {ρ : Rep n (Ol p)}
    (h : ∀ j, Ind j P → Crys (localGaloisComap j k P) (localPullbackRep j ρ)) : cris n p k P ρ :=
  ⟨loc_of a fun j hj => (h j hj).1, h⟩
theorem dR_of_forall_deR_hasHT (a : LocalLiftingRing.At p k P) {ρ : Rep n (Ol p)} {M : (Qb →+* Ql p) → Multiset ℤ}
    (h : ∀ j, Ind j P → DeR (localGaloisComap j k P) (localPullbackRep j ρ) ∧ HasHT (localGaloisComap j k P) (localPullbackRep j ρ) 1 (M j)) :
    deRhamWithHodgeTateWeights n p k P ρ M := ⟨loc_of a fun j hj => (h j hj).1.1, h⟩

theorem local_properties_restrict_iso (hL : T.HodgeTateDeRhamProperties p) {H' : Subgroup (Γ p)} {ρ ρ' : LRep p n} (o : IsOpen (H' : Set (Γ p)))
    (le : H' ≤ H) {X : GL (Fin n) (Qp p)} (e : ∀ g ∈ H', ρ' g = X * ρ g * X⁻¹) :
    (Crys H ρ → Crys H' ρ') ∧ (SSt H ρ → SSt H' ρ') ∧ (DeR H ρ → DeR H' ρ') ∧
    (IsHodgeTateLocal H ρ → IsHodgeTateLocal H' ρ' ∧ ∀ γ M, HasHT H ρ γ M ↔ HasHT H' ρ' γ M) ∧
    ∀ r N, IsWeilDeligneRepOf H ρ r N → IsWeilDeligneRepOf H' ρ' r N := by
  simpa using hL.res n H H' ρ ρ' X 1 o (fun g hg => by simpa using le hg) (by simpa using e)

theorem cris_res (hL : T.HodgeTateDeRhamProperties p) (fd : FiniteDimensional ℚ k') (le : loc k' P ≤ loc k P)
    {σ σ' : Rep n (Ol p)} (e : Iso (loc k' P) (gen σ) (gen σ')) (c : cris n p k P σ) :
    cris n p k' P σ' := cris_mk ⟨fd, c.1.2.1, c.1.2.2.1⟩ fun j hj =>
  (local_properties_restrict_iso hL (isOpen_localGaloisSubgroup hj k') (fun _ a => le a) fun _ a => e.choose_spec _ a).1 (c.2 j hj)
theorem deRham_restrict_iso (hL : T.HodgeTateDeRhamProperties p) (fd : FiniteDimensional ℚ k') (le : loc k' P ≤ loc k P)
    {σ σ' : Rep n (Ol p)} (e : Iso (loc k' P) (gen σ) (gen σ')) {M} (c : deRhamWithHodgeTateWeights n p k P σ M) :
    deRhamWithHodgeTateWeights n p k' P σ' M := dR_of_forall_deR_hasHT ⟨fd, c.1.2.1, c.1.2.2.1⟩ fun j hj =>
  have r := local_properties_restrict_iso hL (isOpen_localGaloisSubgroup hj k') (H := localGaloisComap j k P) (ρ := localPullbackRep j σ) (ρ' := localPullbackRep j σ')
    (fun _ a => le a) fun _ a => e.choose_spec _ a
  ⟨r.2.2.1 (c.2 j hj).1, ((r.2.2.2.1 (hL.hodgeTateOfDeRham _ _ _ (c.2 j hj).1)).2 _ _).1 (c.2 j hj).2⟩

theorem mem_localSubgroup_iff_conj_mem (h : Ind j P) (h' : Ind j' P) {γ : Γ p} (e : ∀ x, γ (j x) = j' x) (δ : Γ p) :
    δ ∈ localGaloisComap j' k P ↔ γ⁻¹ * δ * γ ∈ localGaloisComap j k P := by
  rw [mem_localGaloisSubgroup_iff h, mem_localGaloisSubgroup_iff h', res_conj e]
theorem hasHodgeTateWeights_pullback_conj_iff (h : Ind j P) (h' : Ind j' P) {γ : Γ p} (e : ∀ x, γ (j x) = j' x)
    (ρ : Rep n (Ol p)) (M) :
    HasHT (localGaloisComap j k P) (localPullbackRep j ρ) γ M ↔ HasHT (localGaloisComap j' k P) (localPullbackRep j' ρ) 1 M :=
  forall_congr' fun i => by
    rw [finrank_conj (ρ' := localPullbackRep j' ρ) γ i (mem_localSubgroup_iff_conj_mem h h' e) fun δ _ => by rw [localPullbackRep, localPullbackRep, res_conj e]]
theorem local_properties_change_embedding (hL : T.HodgeTateDeRhamProperties p) (h : Ind j P) (h' : Ind j' P) [FiniteDimensional ℚ k]
    (ρ : Rep n (Ol p)) : (Crys (localGaloisComap j k P) (localPullbackRep j ρ) → Crys (localGaloisComap j' k P) (localPullbackRep j' ρ)) ∧
    (SSt (localGaloisComap j k P) (localPullbackRep j ρ) → SSt (localGaloisComap j' k P) (localPullbackRep j' ρ)) ∧
    (DeR (localGaloisComap j k P) (localPullbackRep j ρ) → DeR (localGaloisComap j' k P) (localPullbackRep j' ρ)) ∧
    (IsHodgeTateLocal (localGaloisComap j k P) (localPullbackRep j ρ) → IsHodgeTateLocal (localGaloisComap j' k P) (localPullbackRep j' ρ)) := by
  obtain ⟨γ, e⟩ := exists_gal h.max h h'
  obtain ⟨a, b, c, d, -⟩ := hL.res n (localGaloisComap j k P) (localGaloisComap j' k P) (localPullbackRep j ρ) (localPullbackRep j' ρ) 1 γ
    (isOpen_localGaloisSubgroup h' k) (fun g => (mem_localSubgroup_iff_conj_mem h h' e g).1) fun g _ => by
      rw [localPullbackRep, localPullbackRep, res_conj e]; simp
  exact ⟨a, b, c, fun x => (d x).1⟩
theorem cris_one (hL : T.HodgeTateDeRhamProperties p) (h : Ind j P) (fd : FiniteDimensional ℚ k) {ρ : Rep n (Ol p)}
    (c : Crys (localGaloisComap j k P) (localPullbackRep j ρ)) : cris n p k P ρ :=
  cris_mk ⟨fd, h.max, Ind.mem h⟩ fun _ h' => (local_properties_change_embedding hL h h' ρ).1 c
theorem deRham_of_one_embedding (hL : T.HodgeTateDeRhamProperties p) (h : Ind j P) (fd : FiniteDimensional ℚ k) {ρ : Rep n (Ol p)}
    {M : (Qb →+* Ql p) → Multiset ℤ} (c : DeR (localGaloisComap j k P) (localPullbackRep j ρ))
    (w : ∀ γ : Γ p, HasHT (localGaloisComap j k P) (localPullbackRep j ρ) γ (M ((γ : Qp p →+* Qp p).comp j))) :
    deRhamWithHodgeTateWeights n p k P ρ M :=
  dR_of_forall_deR_hasHT ⟨fd, h.max, Ind.mem h⟩ fun j' h' => ⟨(local_properties_change_embedding hL h h' ρ).2.2.1 c, by
    obtain ⟨γ, e⟩ := exists_gal h.max h h'
    obtain rfl : (γ : Qp p →+* Qp p).comp j = j' := RingHom.ext e
    exact (hasHodgeTateWeights_pullback_conj_iff h h' e ρ _).1 (w γ)⟩
theorem deRhamWithHodgeTateWeights.ht {ρ : Rep n (Ol p)} {M} (c : deRhamWithHodgeTateWeights n p k P ρ M) (h : Ind j P) (γ : Γ p) :
    HasHT (localGaloisComap j k P) (localPullbackRep j ρ) γ (M ((γ : Qp p →+* Qp p).comp j)) :=
  (hasHodgeTateWeights_pullback_conj_iff h (Ind.gal h γ) (fun _ => rfl) ρ _).2 (c.2 _ (Ind.gal h γ)).2

theorem exists_deRham_weights (hL : T.HodgeTateDeRhamProperties p) {ρ : Rep n (Ol p)} (a : LocalLiftingRing.At p k P)
    (c : ∀ j, Ind j P → DeR (localGaloisComap j k P) (localPullbackRep j ρ)) : ∃ M, deRhamWithHodgeTateWeights n p k P ρ M := by
  have : ∀ j, ∃ M, Ind j P → HasHT (localGaloisComap j k P) (localPullbackRep j ρ) 1 M := fun j => by
    by_cases hj : Ind j P
    · exact ((hL.hodgeTateOfDeRham _ _ _ (c j hj)).2 1).imp fun _ a _ => a.2
    · exact ⟨0, fun a => (hj a).elim⟩
  choose M hM using this
  exact ⟨M, dR_of_forall_deR_hasHT a fun j hj => ⟨c j hj, hM j hj⟩⟩

theorem res_comp (j : Qb →+* Qp p) (s : G) (γ : Γ p) :
    res (j.comp (s : Qb →+* Qb)) γ = s⁻¹ * res j γ * s :=
  AlgEquiv.ext fun x => (j.comp (s : Qb →+* Qb)).injective (by
    rw [res_spec]; simp [res_spec])
theorem Ind.smul {s : G} (h : Ind j (s • P)) : Ind (j.comp (s : Qb →+* Qb)) P := by
  simpa using Ind.comp h s

theorem move (hL : T.HodgeTateDeRhamProperties p) {s : G} (a : LocalLiftingRing.At p k' (s • P))
    (le : ∀ g ∈ loc k' (s • P), s⁻¹ * g * s ∈ loc k P) (σ : Rep n (Ol p)) :
    (cris n p k P σ → cris n p k' (s • P) fun g => σ (s⁻¹ * g * s)) ∧
    ∀ M, deRhamWithHodgeTateWeights n p k P σ M →
      deRhamWithHodgeTateWeights n p k' (s • P) (fun g => σ (s⁻¹ * g * s)) fun j => M (j.comp (s : Qb →+* Qb)) := by
  have := a.1
  have r := fun j (hj : Ind j (s • P)) => local_properties_restrict_iso hL (isOpen_localGaloisSubgroup hj k')
    (H := localGaloisComap (j.comp (s : Qb →+* Qb)) k P) (ρ := localPullbackRep (j.comp (s : Qb →+* Qb)) σ)
    (ρ' := localPullbackRep j fun g => σ (s⁻¹ * g * s)) (X := 1)
    (fun g a => by have := le _ a; rwa [← res_comp] at this)
    fun g _ => by simp [localPullbackRep, gen, res_comp]
  exact ⟨fun c => cris_mk a fun j hj => (r j hj).1 (c.2 _ hj.smul), fun M c => dR_of_forall_deR_hasHT a fun j hj =>
    ⟨(r j hj).2.2.1 (c.2 _ hj.smul).1,
      (((r j hj).2.2.2.1 (hL.hodgeTateOfDeRham _ _ _ (c.2 _ hj.smul).1)).2 _ _).1 (c.2 _ hj.smul).2⟩⟩

theorem cris_and_dR_tensor (hL : T.HodgeTateDeRhamProperties p) {n' : ℕ} {ρ : Rep n (Ol p)} {ρ' : Rep n' (Ol p)}
    {t : Rep (n * n') (Ol p)} (e : ∀ g, (t g).val =
      Matrix.reindex finProdFinEquiv finProdFinEquiv ((ρ g).val ⊗ₖ (ρ' g).val)) :
    (cris n p k P ρ → cris n' p k P ρ' → cris (n * n') p k P t) ∧
    ∀ M M', deRhamWithHodgeTateWeights n p k P ρ M → deRhamWithHodgeTateWeights n' p k P ρ' M' →
      deRhamWithHodgeTateWeights (n * n') p k P t fun j => (M j).bind fun a => (M' j).map (a + ·) := by
  have r := fun j => hL.tens n n' (localGaloisComap j k P) (localPullbackRep j ρ) (localPullbackRep j ρ') (localPullbackRep j t) fun g _ => by
    ext x y
    simp [localPullbackRep, gen, e]
  exact ⟨fun c c' => cris_mk c.1.at fun j hj => (r j).1 (c.2 j hj) (c'.2 j hj),
    fun M M' c c' => dR_of_forall_deR_hasHT c.1.at fun j hj => ⟨(r j).2.1 (c.2 j hj).1 (c'.2 j hj).1,
      ((r j).2.2 (hL.hodgeTateOfDeRham _ _ _ (c.2 j hj).1) (hL.hodgeTateOfDeRham _ _ _ (c'.2 j hj).1)).2 _ _ _
        (c.2 j hj).2 (c'.2 j hj).2⟩⟩

theorem dual_of (hL : T.HodgeTateDeRhamProperties p) (c : ℕ) {θ : G → (Ol p)ˣ}
    (e : ∀ g, eps p g ^ c * ((θ g : Ol p) : Ql p) = 1) (σ : Rep n (Ol p)) :
    (cris n p k P σ → cris n p k P (tw (LocalLiftingRing.dual σ) θ)) ∧ ∀ M, deRhamWithHodgeTateWeights n p k P σ M →
      deRhamWithHodgeTateWeights n p k P (tw (LocalLiftingRing.dual σ) θ) fun j => ((M j).map fun a => -a).map (· - -(c : ℤ)) := by
  have r := fun j => hL.dual n (localGaloisComap j k P) (localPullbackRep j σ) (localPullbackRep j (LocalLiftingRing.dual σ)) fun g _ => by
    rw [localPullbackRep, localPullbackRep, gen, gen, ← map_inv]; rfl
  have e' : ∀ j : Qb →+* Qp p, ∀ g ∈ localGaloisComap j k P, (localPullbackRep j (tw (LocalLiftingRing.dual σ) θ) g).val =
      ((epsL g ^ (-(c : ℤ)) : (Qp p)ˣ) : Qp p) • (localPullbackRep j (LocalLiftingRing.dual σ) g).val := fun j g _ => by
    have := e (res j g)
    rw [eps_res] at this
    ext x y
    simp only [localPullbackRep, gen, tw, dg, map_mul, Units.val_mul, Matrix.GeneralLinearGroup.val_map_apply]
    rw [Matrix.diagonal_map (map_zero _)]
    simp [← eq_inv_of_mul_eq_one_right this]
  have t := fun j => hL.twist n _ _ _ _ (e' j)
  exact ⟨fun x => cris_mk x.1.at fun j hj => (t j).1 ((r j).1 (x.2 j hj)),
    fun M x => dR_of_forall_deR_hasHT x.1.at fun j hj => ⟨(t j).2.2.1 ((r j).2.1 (x.2 j hj).1),
      hasHT_of_epsL_zpow_twist hL _ (e' j) (((r j).2.2 (hL.hodgeTateOfDeRham _ _ _ (x.2 j hj).1)).2 _ _ (x.2 j hj).2)⟩⟩

theorem crystalline_deRham_diagonal_of_eq_on_inertia (hL : T.HodgeTateDeRhamProperties p) {a b : Fin n → G → (Ol p)ˣ} (t : LocalLiftingRing.At p k P)
    (ra : IsRep (loc k P) (dg a)) (rb : IsRep (loc k P) (dg b))
    (e : ∀ j, ∀ g ∈ Ine P ⊓ Gal k, a j g = b j g) :
    (cris n p k P (dg b) → cris n p k P (dg a)) ∧
      ∀ h, deRhamWithHodgeTateWeights n p k P (dg b) h → deRhamWithHodgeTateWeights n p k P (dg a) h := by
  have := t.1
  have u := fun j (hj : Ind j P) => crystalline_deRham_weights_diagonal_unramified_twist hL (H := localGaloisComap j k P) (pullback_diagonal j a ▸ isRepL hj ra)
    (pullback_diagonal j b ▸ isRepL hj rb) fun l g hg d => by
      rw [pullbackCharacter₂, pullbackCharacter₂, e l _ ⟨(res_mem_inertia_iff_degree_zero hj g).2 d, hg.2⟩]
  simp only [← pullback_diagonal] at u
  exact ⟨fun c => cris_mk t fun j hj => (u j hj).1 (c.2 j hj), fun h c => dR_of_forall_deR_hasHT t fun j hj =>
    ⟨((u j hj).2 (c.2 j hj).1).1, ((u j hj).2 (c.2 j hj).1).2 _ _ (c.2 j hj).2⟩⟩

theorem dep_of_dR (hL : T.HodgeTateDeRhamProperties p) {σ : Rep n (Ol p)} {M} (d : deRhamWithHodgeTateWeights n p k P σ M) : LocalLiftingRing.Dep k P M := by
  intro j j' h h' e
  obtain ⟨γ, hγ⟩ := exists_gal d.1.2.1 h h'
  have m : γ ∈ localGaloisComap j k P := (mem_localGaloisSubgroup_iff h).2 (mem_Gal.2 fun x hx => j.injective (by
    rw [res_spec, hγ, e x hx]))
  have a := (hasHodgeTateWeights_pullback_conj_iff h h' hγ σ _).2 (d.2 j' h').2
  refine (d.2 j h).2.uniq fun i => ?_
  rw [a i, ← hL.dep n _ _ 1 γ m, one_mul]

theorem dR_descent_of_le (hL : T.HodgeTateDeRhamProperties p) {σ : Rep n (Ol p)} {M} (t : LocalLiftingRing.At p k P) (le : k ≤ k')
    (r : IsRep (loc k P) σ) (d : deRhamWithHodgeTateWeights n p k' P σ M) : deRhamWithHodgeTateWeights n p k P σ M := by
  have := t.1
  have := d.1.1
  refine dR_of_forall_deR_hasHT t fun j hj => ?_
  have a := (hL.desc n _ _ _ (fun _ a => loc_mono le a) (isRepL hj r)).1 (d.2 j hj).1
  exact ⟨a, (((local_properties_restrict_iso hL (isOpen_localGaloisSubgroup hj k') (fun _ a => loc_mono le a) (X := 1) (by simp)).2.2.2.1
    (hL.hodgeTateOfDeRham _ _ _ a)).2 _ _).2 (d.2 j hj).2⟩

theorem laws (hL : ∀ (p : ℕ) [Fact p.Prime], T.HodgeTateDeRhamProperties p) : LocalLiftingRing.Laws D where
  res _ l _ _ _ _ _ _ _ a le _ _ e := ⟨cris_res (hL l) a.1 le e, fun _ => deRham_restrict_iso (hL l) a.1 le e⟩
  uniq _ _ _ _ _ _ _ _ _ _ d := ⟨fun d' j hj => (d.2 j hj).2.uniq (d'.2 j hj).2,
    fun e => ⟨d.1, fun j hj => e j hj ▸ d.2 j hj⟩⟩
  dep _ l _ _ _ _ _ _ _ := dep_of_dR (hL l)
  ex _ l _ _ _ _ a _ c := exists_deRham_weights (hL l) a fun j hj => (hL l).cris_dR _ _ _ (c.2 j hj)
  desc _ l _ _ _ _ _ _ a _ le r _ _ := dR_descent_of_le (hL l) a le r
  tens _ l _ _ _ _ := ⟨fun _ _ _ _ => (cris_and_dR_tensor (hL l) fun _ => rfl).1,
    fun h h' => ⟨_, fun _ _ _ _ => (cris_and_dR_tensor (hL l) fun _ => rfl).2 h h'⟩⟩
  dual _ l _ _ _ c _ _ e := ⟨fun σ _ => (dual_of (hL l) c e σ).1, fun h => ⟨_, fun r j hj =>
    ⟨((r j hj).1.map neg_injective).map sub_left_injective, by simpa using (r j hj).2⟩,
    fun σ _ => (dual_of (hL l) c e σ).2 h⟩⟩
  move _ l _ _ _ _ _ _ a le := ⟨fun σ _ => (move (hL l) a le σ).1, fun h =>
    ⟨_, fun r _ hj => r _ (Ind.smul hj), fun σ _ => (move (hL l) a le σ).2 h⟩⟩
  ine _ l _ _ _ _ _ t ra rb e c := ⟨(crystalline_deRham_diagonal_of_eq_on_inertia (hL l) t ra rb e).1 c, (crystalline_deRham_diagonal_of_eq_on_inertia (hL l) t ra rb e).2⟩

end PadicHodge
