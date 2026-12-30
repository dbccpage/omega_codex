import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.LocalToGlobal
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.RegularNilpotent

open scoped NumberField Pointwise Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LarsenPink TensorProductLifting

namespace PadicHodge
variable {p : ℕ} [Fact p.Prime] {P : Ideal Zb} {j : Qb →+* Qp p} {n : ℕ} {k k' : Fld}

theorem perm_of_map {α β : Type} [Fintype β] {f g : β → α}
    (h : Finset.univ.val.map f = Finset.univ.val.map g) : ∃ e : Equiv.Perm β, ∀ j, f j = g (e j) := by
  classical
  refine ⟨Equiv.ofFiberEquiv (f := f) (g := g) fun c => Fintype.equivOfCardEq ?_,
    fun j => (Equiv.ofFiberEquiv_map _ j).symm⟩
  have := congrArg (Multiset.count c) h
  simp only [Multiset.count_map, eq_comm (a := c)] at this
  rw [Fintype.card_subtype, Fintype.card_subtype]; exact this

theorem ind_j0 (hP : P.IsMaximal) (hp : (p : Zb) ∈ P) {g : G} (hg : g ∈ Dec P) :
    Ind ((Classical.epsilon fun j : Qb →+* Ql p => Ind j P).comp (g : Qb →+* Qb)) P :=
  Ind.smul (by rw [mem_Dec.1 hg]; exact Classical.epsilon_spec (exists_ind hP hp))

theorem hodgeWeight_eq_of_hasHodgeTateWeights (hL : T.HodgeTateDeRhamProperties p) (t : LocalLiftingRing.At p k P) {g : G} (hg : g ∈ Dec P) {χ : G → (Ol p)ˣ} {a : ℤ}
    (e : j = (Classical.epsilon fun j : Qb →+* Ql p => Ind j P).comp (g : Qb →+* Qb))
    (h : IsHodgeTateLocal (localGaloisComap j k P) (c1 (pullbackCharacter₂ j χ))) (w : HasHT (localGaloisComap j k P) (c1 (pullbackCharacter₂ j χ)) 1 {a}) :
    hw p P χ g = a := by
  have hj : Ind j P := e ▸ ind_j0 t.2.1 t.2.2 hg
  have := t.1
  have r : ∀ k', k ≤ k' → FiniteDimensional ℚ k' →
      HasHT (localGaloisComap j k' P) (localPullbackRep j (dg (n := 1) fun _ => χ)) 1 {a} := fun k' le _ => by
    rw [pullback_diagonal]
    exact (((local_properties_restrict_iso hL (isOpen_localGaloisSubgroup hj k') (fun _ a => loc_mono le a) (X := 1) (by simp)).2.2.2.1
      h).2 _ _).1 w
  obtain ⟨k₁, f₁, h₁⟩ := Classical.epsilon_spec (p := fun a : ℤ => ∃ k : Fld, FiniteDimensional ℚ k ∧
    ∀ k' : Fld, k ≤ k' → FiniteDimensional ℚ k' →
      HasHT (localGaloisComap j k' P) (localPullbackRep j (dg (n := 1) fun _ => χ)) 1 {a}) ⟨a, k, t.1, r⟩
  subst e
  exact Multiset.singleton_inj.1
    ((h₁ (k ⊔ k₁) le_sup_right inferInstance).uniq (r _ le_sup_left inferInstance))

theorem dR_weights_comp_eq_map_hw (hL : T.HodgeTateDeRhamProperties p) {χ : Fin n → G → (Ol p)ˣ} {M} (d : deRhamWithHodgeTateWeights n p k P (dg χ) M) {g : G}
    (hg : g ∈ Dec P) : M ((Classical.epsilon fun j : Qb →+* Ql p => Ind j P).comp (g : Qb →+* Qb)) =
      Finset.univ.val.map fun i => hw p P (χ i) g := by
  obtain ⟨a, b⟩ := d.2 _ (ind_j0 d.1.2.1 d.1.2.2.1 hg)
  rw [pullback_diagonal] at a b
  obtain ⟨-, y2, y3⟩ := hL.diag n _ _ a.1.1
  have t := fun l => hL.hodgeTateOfDeRham _ _ _ (y2.1 a l)
  refine b.uniq (y3 1 _ fun l => ⟨t l, ?_⟩)
  obtain ⟨w, hw'⟩ := ht_one (t l) 1
  rwa [hodgeWeight_eq_of_hasHodgeTateWeights hL d.1.at hg rfl (t l) hw']

theorem weights_eq_map_hodgeWeight (hL : ∀ (p : ℕ) [Fact p.Prime], T.HodgeTateDeRhamProperties p) {ρ : Rep n (Ol p)}
    {χ : Fin n → G → (Ol p)ˣ} {M} (s : LocalLiftingRing.simB D n p k P ρ (dg χ)) (d : deRhamWithHodgeTateWeights n p k P ρ M) {g : G}
    (hg : g ∈ Dec P) : M ((Classical.epsilon fun j : Qb →+* Ql p => Ind j P).comp (g : Qb →+* Qb)) =
      Finset.univ.val.map fun i => hw p P (χ i) g :=
  dR_weights_comp_eq_map_hw (hL p) (LocalLiftingRing.deRham_of_simB (laws hL) d.1.2.2.1 s d) hg

theorem exists_cyc (hL : T.HodgeTateDeRhamProperties p) (c : Fin n → ℕ) (t : LocalLiftingRing.At p k P) :
    ∃ χ : Fin n → G → (Ol p)ˣ, (∀ i g, eps p g ^ c i * ((χ i g : Ol p) : Ql p) = 1) ∧
      cris n p k P (dg χ) ∧ deRhamWithHodgeTateWeights n p k P (dg χ) fun _ => Finset.univ.val.map fun i => (c i : ℤ) := by
  choose χ h1 _ using fun i => LocalLiftingRing.exists_theta (l := p) (c i)
  have := t.1
  have key : ∀ j, Ind j P → ∀ i, Crys (localGaloisComap j k P) (c1 (pullbackCharacter₂ j (χ i))) ∧
      HasHT (localGaloisComap j k P) (c1 (pullbackCharacter₂ j (χ i))) 1 {(c i : ℤ)} := fun j hj i => by
    obtain ⟨a, b⟩ := hL.triv 1 _ (isOpen_localGaloisSubgroup hj k)
    have e : ∀ g ∈ localGaloisComap j k P, (c1 (pullbackCharacter₂ j (χ i)) g).val =
        ((epsL g ^ (-(c i : ℤ)) : (Qp p)ˣ) : Qp p) • ((1 : LRep p 1) g).val := fun g _ => by
      have := h1 i (res j g)
      rw [eps_res] at this
      ext x y
      obtain rfl : x = y := Subsingleton.elim x y
      simp [dgL, pullbackCharacter₂, ← eq_inv_of_mul_eq_one_right this]
    exact ⟨(hL.twist 1 _ _ _ _ e).1 a, by simpa using hasHT_of_epsL_zpow_twist hL _ e (b 1)⟩
  have c : ∀ j, Ind j P → Crys (localGaloisComap j k P) (localPullbackRep j (dg χ)) := fun j hj => by
    rw [pullback_diagonal]; exact (hL.diag n _ _ (isOpen_localGaloisSubgroup hj k)).1.2 fun i => (key j hj i).1
  refine ⟨χ, h1, cris_mk t c, dR_of_forall_deR_hasHT t fun j hj => ⟨hL.cris_dR _ _ _ (c j hj), ?_⟩⟩
  rw [pullback_diagonal]
  exact (hL.diag n _ _ (isOpen_localGaloisSubgroup hj k)).2.2 1 _ fun i =>
    ⟨hL.hodgeTateOfDeRham _ _ _ (hL.cris_dR _ _ _ (key j hj i).1), (key j hj i).2⟩

theorem exists_crystalline_potentiallyDiagonalisable_lift_trivial (hL : T.HodgeTateDeRhamProperties p) (S : T.ConnectsRelationProperties) (t : LocalLiftingRing.At p k P) (le : loc k P ≤ Gal (cyc p)) :
    ∃ ρ : Rep n (Ol p), IsRep (loc k P) ρ ∧ (∀ g ∈ loc k P, AutomorphyLiftingStatement.red ρ g = 1) ∧ LocalLiftingRing.pd D n p k P ρ ∧
      cris n p k P ρ ∧ eta n p k P ρ := by
  obtain ⟨χ, h1, c, d⟩ := exists_cyc hL (fun i : Fin n => i.val) t
  have r := c.1.2.2.2
  obtain ⟨k', l', f', s⟩ := S.latticesConnectOverExtension₂ n p k P _ _ t r r (iso_of_eq fun _ _ => rfl) c
  have c' := cris_res hL f' (loc_mono l') (iso_of_eq fun _ _ => rfl) c
  refine ⟨dg χ, r, fun g hg => ?_, ⟨t.1, t.2.1, t.2.2, r, ⟨k', l', f', c', χ, c'.1.2.2.2, c', s⟩,
    _, d, fun _ _ => ⟨Finset.univ.nodup.map fun a b e => Fin.ext (by simpa using e), by simp⟩⟩, c, d⟩
  obtain ⟨e, he, he'⟩ := AutomorphyLiftingStatement.eps_res (l := p) g
  have : ∀ i, IsLocalRing.residue (Ol p) (χ i g) = 1 := fun i => by
    have h2 : e ^ i.val * χ i g = 1 := Subtype.ext (by simpa [he] using h1 i g)
    simpa [he', modCyclotomicCharacter_one (le hg)] using congrArg (IsLocalRing.residue (Ol p)) h2
  ext a b
  by_cases h : a = b <;> simp [AutomorphyLiftingStatement.red, dg, h, this]

theorem IsWeilDeligneRepOf.congr {H : Subgroup (Γ p)} {ρ : LRep p n} {r r' N} (h : IsWeilDeligneRepOf H ρ r N)
    (e : ∀ g ∈ H, r' g = r g) : IsWeilDeligneRepOf H ρ r' N := by
  obtain ⟨a, H', W, b, c, d, f, g⟩ := h
  exact ⟨a, H', W, b, c, d, f, fun x hx u v w => e x hx ▸ g x hx u v w⟩

section
open WeilDeligneTheory GaloisComparison
variable [FiniteDimensional ℚ k] [FiniteDimensional ℚ k'] [P.IsMaximal] {E : Type} [Field E]
theorem qq_zpow_deg_eq_of_le (h : k ≤ k') {w : G} (hw : w ∈ WW k' P) (a : ℤ) :
    (qq k' P : E) ^ (deg k' P w * a) = (qq k P : E) ^ (deg k P w * a) := by
  obtain ⟨f, -, hf⟩ := exists_residueCard_eq_pow₃ h P
  rw [deg_sub h hf hw, hf, Nat.cast_pow, ← zpow_natCast, ← zpow_mul, mul_assoc]
noncomputable def restrictWeilDeligne (h : k ≤ k') (V : WeilDeligneRep₂ k P E n) : WeilDeligneRep₂ k' P E n where
  ρ := V.ρ.comp (Subgroup.inclusion (weilGroup_le_of_le h))
  N := V.N
  smooth := V.smooth.imp fun _ a => ⟨a.1, fun g b c => a.2 _ (inertia_le_of_le h b) c⟩
  nil := V.nil
  rel w := by
    have := qq_zpow_deg_eq_of_le (E := E) h w.2 1
    rw [mul_one, mul_one] at this
    rw [this]; exact V.rel _

theorem restrictWeilDeligne_frobeniusSemisimple_isSp (h : k ≤ k') {V V' : WeilDeligneRep₂ k P E n} (a : V.IsFrobeniusSemisimplification V') (b : V'.IsSpecialUnramifiedTwist) :
    (restrictWeilDeligne h V).IsFrobeniusSemisimplification (restrictWeilDeligne h V') ∧ (restrictWeilDeligne h V').IsSpecialUnramifiedTwist := by
  obtain ⟨f, -, hf⟩ := exists_residueCard_eq_pow₃ h P
  obtain ⟨α, X, b1, b2⟩ := b
  obtain ⟨a0, F, u, a1, a2, -, -, a5⟩ := a
  refine ⟨⟨a0, ⟨Phi k' P, by simpa using inv_mem (mem_weilGroup_of_isFrob (frob_Phi k' P))⟩, u ^ f, frob_Phi k' P,
    ?_, ?_, isSemisimple_of_conj_eq_diagonal (b2 _), fun w => ?_⟩, α ^ f, X, b1, fun w => ?_⟩
  · rw [Units.val_pow_eq_pow_val, ← mul_geom_sum]
    exact (Commute.sum_right _ _ _ fun i _ =>
      ((Commute.refl _).sub_left (.one_left _)).pow_right i).isNilpotent_mul_right a2
  · refine Units.val_pow_eq_pow_val u f ▸ Commute.pow_left ?_ f
    have key : ∀ w, Commute u.val (V.ρ w) := fun w => by
      have d : deg k P (F⁻¹ : WW k P) = 1 := deg_frob a1
      have e := map_mul V'.ρ F⁻¹ w
      rw [a5, a5, a5, Subgroup.coe_mul, deg_mul F⁻¹.2 w.2, d, zpow_add, zpow_one, map_mul,
        Units.val_mul, ← mul_assoc, ← mul_assoc, Units.mul_left_inj, mul_assoc, mul_assoc] at e
      exact (((Group.isUnit F⁻¹).map V.ρ).mul_left_cancel e).symm
    exact key _
  · refine (a5 _).trans ?_
    rw [← zpow_natCast, ← zpow_mul, ← deg_sub h hf w.2]; rfl
  · refine (b2 _).trans (congrArg _ (funext fun i => ?_))
    rw [← mul_neg, ← mul_neg, qq_zpow_deg_eq_of_le h w.2, ← zpow_natCast α, ← zpow_mul, mul_neg (f : ℤ),
      ← deg_sub h hf w.2]; rfl
end

theorem special_restrict_iso (hL : T.HodgeTateDeRhamProperties p) (le : k ≤ k') (fd : FiniteDimensional ℚ k') {ρ ρ' : Rep n (Ol p)}
    (e : Iso (loc k' P) (gen ρ) (gen ρ')) (s : spP n p k P ρ) : spP n p k' P ρ' := by
  obtain ⟨s1, s2, V, V', s3, s4, s5⟩ := s
  have := s1.1.1
  have := s1.1.2.1
  have d := deRham_restrict_iso hL fd (loc_mono le) e s2
  have r := fun j (hj : Ind j P) => local_properties_restrict_iso hL (isOpen_localGaloisSubgroup hj k') (H := localGaloisComap j k P) (ρ := localPullbackRep j ρ)
    (ρ' := localPullbackRep j ρ') (fun _ a => loc_mono le a) fun _ a => e.choose_spec _ a
  refine ⟨⟨d.1, fun j hj => (r j hj).2.1 (s1.2 j hj)⟩, d, restrictWeilDeligne le V, restrictWeilDeligne le V',
    ⟨d.1, fun j hj => ((r j hj).2.2.2.2 _ _ (s3.2 j hj)).congr fun g hg => ?_⟩, restrictWeilDeligne_frobeniusSemisimple_isSp le s4 s5⟩
  by_cases h : res j g ∈ WeilDeligneTheory.WW k' P
  · simp only [WeilDeligneTheory.subgroupExtendByZero₃, dif_pos h, dif_pos (WeilDeligneTheory.weilGroup_le_of_le le h)]; rfl
  · have h' : res j g ∉ WeilDeligneTheory.WW k P := fun a => h (by rw [WeilDeligneTheory.weilGroup_eq_inf_gal le]; exact ⟨a, hg.2⟩)
    simp only [WeilDeligneTheory.subgroupExtendByZero₃, dif_neg h, dif_neg h']

theorem exists_flag_unramified_of_special (hW : T.WeilDeligneProperties p) (hn : 0 < n) {ρ : Rep n (Ol p)} (s : spP n p k P ρ) :
    ∃ χ, Flag (loc k P) ρ χ ∧ ∀ g ∈ Ine P ⊓ Gal k, χ g = 1 := by
  obtain ⟨s1, s2, V, V', s3, s4, α, Y, s5, -⟩ := s
  obtain ⟨j, h⟩ := exists_ind s1.1.2.1 s1.1.2.2.1
  obtain ⟨χ, X, a, b⟩ := hW.ord n _ _ _ _ (s1.2 j h) (s2.2 j h).1 (s3.2 j h) (fun z => by
    have := congrFun (congrFun (WeilDeligneTheory.conj_eq.2 (SemiconjBy.pow_right (WeilDeligneTheory.conj_eq.1 s5) (n - 1)))
      ⟨0, hn⟩) ⟨n - 1, by omega⟩
    rw [s4.1, z, WeilDeligneTheory.jordanBlock_pow_apply] at this
    simp at this) (s2.ht h)
  have e := Function.leftInverse_invFun (res_inj j)
  refine ⟨fun g => χ (Function.invFun (res j) g), ⟨loc_all h fun x hx => loc_all h fun y hy => ?_,
    X, loc_all h fun x hx => ?_⟩, fun g hg => ?_⟩
  · simp only [← map_mul, e x, e y, e (x * y)]
    have m : X * localPullbackRep j ρ (x * y) * X⁻¹ = X * localPullbackRep j ρ x * X⁻¹ * (X * localPullbackRep j ρ y * X⁻¹) := by
      rw [(s1.2 j h).1.2.1 x hx y hy]; group
    have c := (b _ (mul_mem hx hy)).2 ⟨0, hn⟩
    rw [m, Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single ⟨0, hn⟩ (fun c _ hc => by
      rw [(b y hy).1 (i := c) (j := ⟨0, hn⟩) (Fin.lt_def.2 (Nat.pos_of_ne_zero fun z => hc (Fin.ext z))), mul_zero]) (by simp),
      (b x hx).2, (b y hy).2] at c
    exact Units.ext (by simpa using c.symm)
  · simp only [e x, eps_res]; exact b x hx
  · obtain ⟨γ, rfl⟩ := res_surj h.max h (Ine_le_Dec P hg.1)
    simp only [e γ]
    exact a γ ((mem_localGaloisSubgroup_iff h).2 hg.2) ((res_mem_inertia_iff_degree_zero h γ).1 hg.1)

section world
variable (hL : ∀ (p : ℕ) [Fact p.Prime], T.HodgeTateDeRhamProperties p) {m : ℕ} (W : World m)
theorem pcr_of_pct (c : W.cris = cris m) (e : W.pct = pct m) (l : ℕ) [Fact l.Prime] (k : Fld) (P ρ q θ)
    (_ : FiniteDimensional ℚ k) (h : W.pct l k P ρ q θ) : IsPotentiallyCrystalline W l k P ρ := by
  rw [e] at h; rw [IsPotentiallyCrystalline, c]; exact h.1
include hL
theorem w_cris_res (c : W.cris = cris m) (l : ℕ) [Fact l.Prime] (k k' : Fld) (P ρ)
    (_ : FiniteDimensional ℚ k) (f : FiniteDimensional ℚ k') (le : loc k' P ≤ loc k P) :
    W.cris l k P ρ → W.cris l k' P ρ := by
  rw [c]; exact cris_res (hL l) f le (iso_of_eq fun _ _ => rfl)
theorem cris_dg_of_eq_on_inertia (c : W.cris = cris m) (l : ℕ) [Fact l.Prime] (k : Fld) (P)
    (a b : Fin m → G → (Ol l)ˣ) (f : FiniteDimensional ℚ k) (hP : P.IsMaximal) (hl : (l : Zb) ∈ P)
    (ra : IsRep (loc k P) (dg a)) (rb : IsRep (loc k P) (dg b))
    (e : ∀ j, ∀ g ∈ Ine P ⊓ Gal k, a j g = b j g) : W.cris l k P (dg b) → W.cris l k P (dg a) := by
  rw [c]; exact (crystalline_deRham_diagonal_of_eq_on_inertia (hL l) ⟨f, hP, hl⟩ ra rb e).1
theorem exists_perm_hodgeWeight_eq (X : Ext W) (e : W.eta = eta m) (s : W.simB = LocalLiftingRing.simB D m) (x : X.hw = hw)
    (l : ℕ) [Fact l.Prime] (k : Fld) (P : Ideal Zb) (ρ χ) (_ : FiniteDimensional ℚ k)
    (_ : P.IsMaximal) (_ : (l : Zb) ∈ P) (a : W.eta l k P ρ) (b : W.simB l k P ρ (dg χ)) :
    ∀ g ∈ Dec P, ∃ e : Equiv.Perm (Fin m), ∀ j, X.hw l P (χ j) g = (e j).val := fun g hg => by
  rw [e] at a; rw [s] at b; rw [x]
  exact perm_of_map (weights_eq_map_hodgeWeight hL b a hg).symm
theorem w_stable_cris (c : W.cris = cris m) : World.Stable W.cris := by
  rw [c]; exact fun l _ _ _ _ _ _ le f e => cris_res (hL l) f (loc_mono le) e
theorem w_stable_eta (c : W.eta = eta m) : World.Stable W.eta := by
  rw [c]; exact fun l _ _ _ _ _ _ le f e => deRham_restrict_iso (hL l) f (loc_mono le) e
theorem stable_special (hm : 0 < m) (c : W.sp = sp m) : World.Stable W.sp := by
  rw [c]
  exact fun l _ k k' P ρ ρ' le f e h => h.imp (fun a => ⟨a.1, special_restrict_iso (hL l) le f e a.2⟩)
    fun a => ⟨a.1, (WeilDeligneTheory.spFacts m hm).stable l k k' P ρ ρ' a.1 le f e a.2⟩
theorem w_ord_lift (S : T.ConnectsRelationProperties) (c : W.cris = cris m) (e : W.eta = eta m) (d : W.pd = LocalLiftingRing.pd D m)
    (l : ℕ) [Fact l.Prime] (k : Fld) (P : Ideal Zb) (f : FiniteDimensional ℚ k) (hP : P.IsMaximal)
    (hl : (l : Zb) ∈ P) (le : loc k P ≤ Gal (cyc l)) : ∃ ρ : Rep m (Ol l), IsRep (loc k P) ρ ∧
      (∀ g ∈ loc k P, AutomorphyLiftingStatement.red ρ g = 1) ∧ W.pd l k P ρ ∧ W.cris l k P ρ ∧ W.eta l k P ρ := by
  rw [c, e, d]; exact exists_crystalline_potentiallyDiagonalisable_lift_trivial (hL l) S ⟨f, hP, hl⟩ le
theorem w_is (X : Ext W) (s : W.simB = LocalLiftingRing.simB D m) (v : X.V.simB = LocalLiftingRing.simB D (m * m))
    (c : W.cris = cris m) (d : W.pd = LocalLiftingRing.pd D m) (e : W.eta = eta m) : LocalLiftingRing.HasConcreteFields D W X :=
  ⟨s, v, c, d, LocalLiftingRing.eta_of (laws hL) _ fun _ _ _ _ _ => by rw [e]; rfl⟩
omit hL in
theorem w_lemma71 (hW : ∀ (p : ℕ) [Fact p.Prime], T.WeilDeligneProperties p) (hm : 0 < m) (c : W.sp = sp m)
    (l : ℕ) [Fact l.Prime] (k : Fld) (P : Ideal Zb) (ρ) (_ : FiniteDimensional ℚ k) (_ : P.IsMaximal)
    (_ : IsRep (loc k P) ρ) (h : W.sp l k P ρ) :
    ∃ χ, Flag (loc k P) ρ χ ∧ ∀ g ∈ Ine P ⊓ Gal k, χ g = 1 := by
  rw [c] at h
  exact h.elim (fun a => exists_flag_unramified_of_special (hW l) hm a.2) fun a => (WeilDeligneTheory.spFacts m hm).l71 l k P ρ a.1 a.2
end world

end PadicHodge
