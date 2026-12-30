import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.LimitFields.AlgebraicTwists
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.LimitFields.Reciprocity
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Setting
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Fields
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Bundles.Character
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.FunctionalEquation.LimitValues

noncomputable section
namespace ArtinSoluble.L.Fam.RootNumber₂
open Filter Topology Function FamilyFunctionalEquation
open Z (Form IsFieldSeq IsSetSeq IsPadicAvatar₂ los los_eventually_forall ofRoots almostAll)
open ArtinGalois.Z (epsF)
open C.Zeta (pl grp)
variable {p : ℕ} [hp : Fact p.Prime] {B : Base p} [IsIso B] {W : Basic} {t : Bool} {k : GQ → ℤ} {π π₁ : Form} {v : QPlace} {χ : GQ → ℂ_[p]}
  (D : Setting p) {w : Place p} {S : Set (Place p)}

theorem conj_mem_F : complexConjugation p ∈ D.F := by simpa using D.F_real 1

theorem conj_notMem : complexConjugation p ∉ D.E.E ∧ D.c⁻¹ * complexConjugation p ∉ D.K :=
  ⟨by simpa using D.E.complex 1, fun h => D.Kc_totallyComplex 1 (by simpa using D.mem_Kc.2 (.inr h))⟩

theorem inv_mul_complexConjugation_mem : D.c⁻¹ * complexConjugation p ∈ D.kF := ⟨D.F.toSubgroup.mul_mem (inv_mem D.c_mem_F) (conj_mem_F D),
  (Subgroup.mul_mem_iff_of_index_two D.E.index_eq).2 (by simp [D.c_notMem_E, conj_notMem D])⟩

theorem c_notMem : D.c ∉ D.B.E₀ := fun h => D.B.complexConjugation_notMem_E₀ (by simpa using mul_mem h (D.kF_le (inv_mul_complexConjugation_mem D)))

theorem of_inert (h : D.c • w ∈ w.prime D.K) : complexConjugation p • w ∉ w.prime D.K ∧ ∀ g ∈ D.K, g ∈ w.D → g ∈ D.Kω := by
  obtain ⟨φ, f⟩ := w.exists_isFrob D.F
  let H : Subgroup (𝔾 p) := {
    carrier := {g | ∃ n : ℤ, ∃ k ∈ D.K1, k * φ ^ n = g}
    one_mem' := ⟨0, 1, by simp⟩
    mul_mem' := by rintro _ _ ⟨m, x, a, rfl⟩ ⟨n, y, b, rfl⟩; exact ⟨m + n, _, mul_mem a (D.conj_mem_K1 (Subgroup.zpow_mem _ f.1 m) b), by group⟩
    inv_mem' := by rintro _ ⟨m, x, a, rfl⟩; exact ⟨-m, _, D.conj_mem_K1 (Subgroup.zpow_mem _ f.1 (-m)) (inv_mem a), by group⟩ }
  have le : D.K1.toSubgroup ≤ H := fun g h => ⟨0, g, h, by simp⟩
  have gen := f.D_le (H.isClosed_of_isOpen (Subgroup.isOpen_mono le D.K1.isOpen)) (le_trans (D.K1_unram w) le) ⟨1, 1, by simp⟩
  have even {n : ℤ} : Even n → φ ^ n ∈ D.E.E := fun ⟨m, e⟩ => by rw [e, zpow_add]; exact Subgroup.mul_self_mem_of_index_two D.E.index_eq _
  obtain ⟨Q, _, _, π, -, ker, -⟩ := G.Fld.corr D.K_galois
  have key (c : D.F.toSubgroup) (n : c.1 ∉ D.E.E) : c.1 • w ∈ w.prime D.K → φ ∉ D.E.E ∧ ∃ a : ℤ, Odd a ∧ π c = π ⟨φ, f.1⟩ ^ a := by
    rintro ⟨x, hx, e⟩
    obtain ⟨a, k, m, e⟩ := @gen (x⁻¹ * c) ⟨by simp [Place.mem_D, mul_smul, ← e], D.F.toSubgroup.mul_mem (inv_mem (D.K_le_F hx)) c.2⟩
    rw [eq_inv_mul_iff_mul_eq, ← mul_assoc] at e
    have m := mul_mem hx (D.K1_le_K m)
    have n : φ ^ a ∉ D.E.E := fun h => n (e ▸ mul_mem (D.K_le_E m) h)
    refine ⟨mt (zpow_mem · a) n, a, Int.not_even_iff_odd.1 (mt even n), ?_⟩
    rw [← show ⟨_, D.K_galois.le m⟩ * ⟨φ, f.1⟩ ^ a = c from Subtype.ext e, map_mul, map_zpow, mul_eq_right, ker]; exact m
  obtain ⟨n, a, ⟨i, rfl⟩, ea⟩ := key ⟨_, D.c_mem_F⟩ D.c_notMem_E h
  refine ⟨fun h => ?_, fun g m d => D.mem_Kω.2 ⟨m, ?_⟩⟩
  · obtain ⟨-, b, ⟨j, rfl⟩, eb⟩ := key ⟨_, conj_mem_F D⟩ (conj_notMem D).1 h
    have x := (ker (⟨_, D.c_mem_F⟩ * ⟨_, D.c_mem_F⟩)).2 (D.N_le_K D.c_sq)
    have y := (ker (⟨_, conj_mem_F D⟩ * ⟨_, conj_mem_F D⟩)).2 (show complexConjugation p * complexConjugation p ∈ _ from complexConjugation_sq₂ (p := p) ▸ one_mem _)
    refine (conj_notMem D).2 ((ker (⟨_, D.c_mem_F⟩⁻¹ * ⟨_, conj_mem_F D⟩)).1 ?_)
    simp only [map_mul, map_inv, ea, eb, ← zpow_neg, ← zpow_add, ← orderOf_dvd_iff_zpow_eq_one] at x y ⊢
    exact ((x.mul_right j).sub (y.mul_right i)).trans (dvd_of_eq (by ring))
  obtain ⟨b, k, hk, rfl⟩ := gen ⟨d, D.K_le_F m⟩
  obtain ⟨j, rfl⟩ | ⟨j, rfl⟩ := b.even_or_odd
  · rw [zpow_add, map_mul, map_mul, Int.units_mul_self, mul_one, (D.mem_Kω.1 (D.K1_le_Kω hk)).2]
  · rw [mul_mem_cancel_left (D.K1_le_K hk), zpow_add_one] at m
    exact (n ((mul_mem_cancel_left (even (even_two_mul j))).1 (D.K_le_E m))).elim

theorem two_dvd : 2 ∣ D.K.toSubgroup.relIndex (D.B.LimitFieldOfE ⊓ D.B.E₀).toSubgroup := by
  rw [← Subgroup.relIndex_mul_relIndex D.K.toSubgroup D.kF (D.B.LimitFieldOfE ⊓ D.B.E₀).toSubgroup D.K_le_kF (le_inf (D.isOver le_rfl).1 D.kF_le)]
  refine ((Nat.not_odd_iff_even.1 fun o => (conj_notMem D).2 (G.Fld.of_sq ⟨D.K_le_kF, fun _ h _ => D.conj_mem_K h.1⟩ o (inv_mul_complexConjugation_mem D) ?_)).mul_right _).two_dvd
  simpa [mul_assoc, inv_eq_of_mul_eq_one_left complexConjugation_sq₂] using mul_mem (show _ ∈ D.K from D.N_le_K (inv_mem D.c_sq)) (D.c_central _ (conj_mem_F D))

theorem four_dvd : 4 ∣ D.K.toSubgroup.relIndex D.B.E₀ := by
  have o := D.isOver D.K_le_kF
  have := Subgroup.normal_of_index_eq_two D.B.index_EL_eq_two
  rw [← Subgroup.relIndex_mul_relIndex _ _ _ (le_inf o.1 o.2) inf_le_right, Subgroup.inf_relIndex_right,
    ((Nat.dvd_prime Nat.prime_two).1 ((Subgroup.relIndex_dvd_index_of_normal D.B.LimitFieldOfE.toSubgroup D.B.E₀).trans D.B.index_EL_eq_two.dvd)).resolve_left fun h => ?_]
  · exact mul_dvd_mul_right (two_dvd D) 2
  obtain ⟨g, m, e⟩ := D.B.exists_place (D.B.place_mem D.c)
  obtain ⟨s, e⟩ := D.B.place_eq_iff.1 e.symm
  refine D.c_notMem_E ?_
  rw [e, D.E_eq, ← D.B.dec_one]; exact mul_mem D.B.auxElement_mem_limitFieldOfE (Subgroup.relIndex_eq_one.1 h m)

theorem mul_mem_F₀ {a b} : a * b ∈ grp B.F₀ ↔ (a ∈ grp B.F₀ ↔ b ∈ grp B.F₀) := Subgroup.mul_mem_iff_of_index_two
  ((Subgroup.index_comap_of_surjective _ (f := (toAbsoluteGalois p).toMonoidHom) fun g => ⟨ofAbsGaloisRat p g, by simp⟩).symm.trans B.index_E₀)

theorem ofAbsGaloisRat_mem {g} : ofAbsGaloisRat p g ∈ B.E₀ ↔ g ∈ grp B.F₀ := show toAbsoluteGalois p (ofAbsGaloisRat p g) ∈ grp B.F₀ ↔ _ by rw [toAbsGaloisRat_ofAbsGaloisRat]

variable (B W t) in
def centralCriticalWeights (g : GQ) : ℤ := if B.side (ofAbsGaloisRat p g) = t then W.top + 1 else -W.top

theorem weights_critical : Crit B W t (centralCriticalWeights B W t) := ⟨fun _ h => (lt_add_one _).trans_eq (if_pos h).symm, fun _ h => (if_neg h).le⟩

theorem centralCriticalWeights_mul (g a) (m : a ∈ grp B.F₀) : centralCriticalWeights B W t (g * a) = centralCriticalWeights B W t g := by
  by_cases h : g ∈ grp B.F₀ <;> simp only [centralCriticalWeights, Base.side, ofAbsGaloisRat_mem, mul_mem_F₀, m, h, iff_true]

theorem weights_mul_of_notMem {a} (n : a ∉ grp B.F₀) (g) : centralCriticalWeights B W t (a * g) = 1 - centralCriticalWeights B W t g ∧ centralCriticalWeights B W t (g * a) = 1 - centralCriticalWeights B W t g := by
  by_cases m : g ∈ grp B.F₀ <;> simp only [centralCriticalWeights, Base.side, ofAbsGaloisRat_mem, mul_mem_F₀, m, n] <;> cases t <;> simp [add_comm]

theorem weights_conj_mul (g) : centralCriticalWeights B W t (Qb.conj * g) = 1 - centralCriticalWeights B W t g :=
  (weights_mul_of_notMem (by rw [← ofAbsGaloisRat_mem, B.mem_E₀, toAbsGaloisRat_ofAbsGaloisRat]; exact B.conj_root_ne) g).1

section
variable {L : LimitField p} [ov : B.Over L.toSubgroup]

variable (B W t L S) in
theorem exists_isLift_centralCriticalWeights [Fact (IsLevel L.toSubgroup S)] : ∃ (ξ : Chars (Cl L.toSubgroup S) ℂ_[p]) (χ' : _), IsLift B (ξ.comp (toCl _ S)) χ' (centralCriticalWeights B W t) := by
  have o : IsOpen ((B.E.toSubgroup ⊓ grp B.F₀ : Subgroup GQ) : Set GQ) := B.E.isOpen.inter B.F₀.fixingSubgroup_isOpen
  obtain ⟨α, ch, wt, nr⟩ := Z.PadicHeckeCharacter.exists_alg (B := B.toZ) (k := centralCriticalWeights B W t) (w := 1) o
    (fun g => by simp only [Subgroup.mem_inf, mul_mem_F₀, Subgroup.mul_mem_iff_of_index_two B.index, inv_mem_iff]; tauto)
    (fun g x m => centralCriticalWeights_mul g x m.2) (by simp [weights_conj_mul])
  let j : L.toSubgroup →ₜ* ↥(B.E.toSubgroup ⊓ grp B.F₀) := ⟨.mk' (fun x => ⟨toAbsoluteGalois p x, ov.le_E x.2, ov.le_E₀ x.2⟩) fun _ _ => Subtype.ext (map_mul ..),
    ((toAbsoluteGalois p).continuous.comp continuous_subtype_val).subtype_mk _⟩
  have ch' := Z.PadicHeckeCharacter.char_coe.2 ch
  obtain ⟨ξ, e⟩ := LimitFieldTwists.exists_cl (S := S) ((LimitFieldTwists.hom ch').comp j)
    (fun g => by have := nr (toAbsoluteGalois p g); rwa [← norm_algebraMap' ℂ_[p], map_sub, map_one] at this)
    (LimitFieldTwists.unr_of_lim (χ' := fun _ g => α g) (Fact.out : IsLevel L.toSubgroup S).stable
      (fun s m => (ch'.cont.continuousAt (o.mem_nhds (j ⟨_, m⟩).2)).tendsto.comp (show Tendsto s _ (𝓝 (toAbsoluteGalois p _)) by rw [toAbsGaloisRat_ofSeq]; exact tendsto_ultralimit s))
      fun v s n m I => by
        filter_upwards [(Hecke.setSeq_p.not_mem v).1 fun e => n ((Fact.out : IsLevel L.toSubgroup S).pPlaces_subset e),
          (Z.toGQ_ofSeq_mem_iff_eventually ⟨_, o⟩ s).1 (j ⟨_, m⟩).2] with m a b using ch'.unr _ a _ b (I m))
  exact ⟨ξ, _, HasWt.isLift (α := fun g => α g) (Z.PadicHeckeCharacter.isAlg_iff.2 ⟨o, α, { ch with unr := by simp }, wt, fun _ _ => rfl⟩) inf_le_left
    fun g => ⟨(j g).2, congrArg Units.val (e g).symm⟩⟩

theorem fin_of_lift {ψ : Ch L} {ψ'} (h : IsLift B ψ ψ' 0) : IsOfFinOrder ψ := by
  obtain ⟨G, α, n, n0, al, e⟩ := h.exists_fixed
  obtain ⟨m, m0, o⟩ := Z.PartialLFunctionIdentity.finite_of_zero al
  have := G.quotient_finite_of_isOpen (Z.PadicHeckeCharacter.isAlg_iff.1 al).1
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨G.index.factorial * (n * m), by positivity, ContinuousMonoidHom.ext fun g => Units.ext ?_⟩
  have h : toAbsoluteGalois p (g ^ G.index.factorial).1 ∈ G := by
    rw [Subgroup.coe_pow, map_pow]; exact G.pow_mem_of_index_ne_zero_of_dvd G.index_ne_zero_of_finite _ fun _ => Nat.dvd_factorial
  rw [ContinuousMonoidHom.pow_apply, pow_mul, ← map_pow, Units.val_pow_eq_pow_val, pow_mul, ← e _ h, pow_right_comm, o _ h, one_pow]; rfl
end

variable [Fact (IsLevel D.K.toSubgroup S)]

theorem torsion_of {g : D.GK} (h : D.toT S g = 1) (cS : ∀ w, D.c • w ∈ S → w ∈ S) : toCl _ S g / toCl _ S (D.cK g) ∈ CommGroup.torsion _ := by
  suffices toTorus _ S g / toTorus _ S (D.cK g) = 1 from (IsFiniteZpModule.isClosed_torsion (p := p)).closure_subset ((QuotientGroup.eq_one_iff _).1 this)
  by_contra n
  obtain ⟨a, n⟩ := MatRep.SelmerDeterminantNonvanishing.exists_form (p := p) (fun _ : Fin 1 => _) fun _ => n
  let f := a.comp (toTorus _ S)
  have un {w} (n : w ∉ S) (g : D.GK) (m : g.1 ∈ w.I) : f g = 1 := (congrArg (a.comp (Torus.ofCl _ S)) (LimitFieldTwists.toCl_inertia n g m)).trans (map_one _)
  refine n 0 ((map_div a _ _).trans (toTor_eq_one.1 h (fun g => (f g / f (D.cK g)).toAdd)
    ⟨f.continuous.div' (f.comp D.cK).continuous, fun x y => by simp; ring, fun w n g m => ?_, fun x y e => ?_⟩))
  · rw [un n g m, un (mt (cS w) n) _ (show D.c * g * D.c⁻¹ ∈ _ by simpa [Place.mem_I_smul, mul_assoc] using m)]; simp
  · obtain rfl : y = D.cK x := Subtype.ext e
    let n : D.GK := ⟨_, D.N_le_K D.c_sq⟩
    simp [show D.cK (D.cK x) = n * x * n⁻¹ by ext; simp [n, mul_assoc]]

variable (W t) in
theorem exists_anti [IsIso D.B] [IsFiniteZpModule p (D.T S)] (cS : ∀ w, D.c • w ∈ S → w ∈ S) {η : Chars (Cl D.K.toSubgroup S) ℂ_[p]}
    (d : ∀ g : D.GK, C.cyc p (toAbsoluteGalois p g) = η (toCl _ S g) * η (toCl _ S (D.cK g))) : ∃ δ : Chars (D.T S) ℂ_[p],
    ∀ μ : Ch D.K, IsOfFinOrder μ → ∃ χ', IsLift D.B (tw μ (η * δ.comp (D.classGroupToMinusQuotient S))) χ' (centralCriticalWeights D.B W t) := by
  obtain ⟨ξ, _, li⟩ := exists_isLift_centralCriticalWeights D.B W t S D.K
  obtain ⟨α, rfl⟩ := mul_left_surjective η ξ
  let β : Ch D.K := α.comp (toCl _ S) * (α.comp (toCl _ S)).comp D.cK
  have du : FamilyFunctionalEquation.Dual ((η * α).comp (toCl _ S)) ((η * α).comp (toCl _ S) * β⁻¹) fun _ => D.conj_mem_K D.c_mem_F := fun g => (d g).trans (by
    have (a b x y : ℂ_[p]ˣ) : (a * b : ℂ_[p]) = (b * y * (a * x * (x * y)⁻¹) : ℂ_[p]ˣ) := by simp; field_simp
    exact this _ _ (α (toCl _ S g)) (α (toCl _ S (D.cK g))))
  have l := li.mul ((du.lift li (exists_near _ _).choose_spec).zpow (-1))
  simp only [(weights_mul_of_notMem (B := D.B) (a := (toAbsoluteGalois p D.c)⁻¹) (mt inv_mem_iff.1 (c_notMem D)) _).2, neg_sub, sub_add_cancel, neg_one_smul, add_neg_cancel] at l
  rw [zpow_neg_one, mul_inv, mul_inv_cancel_left, inv_inv] at l
  obtain ⟨n, n0, e⟩ := (fin_of_lift l).exists_pow_eq_one
  have := IsFiniteZpModule.finite_torsion (p := p) (G := Cl D.K.toSubgroup S)
  obtain ⟨m, m0, tor⟩ := Monoid.ExponentExists.of_finite (G := CommGroup.torsion (Cl D.K.toSubgroup S))
  obtain ⟨δ, hδ, -⟩ := Chars.exists_extend (p := p) (D.classGroupToMinusQuotient S ^ (m * 2 * n)) (α ^ (m * 2 * n)) ((toCl_surjective _ _).forall.2 fun g h => by
    rw [ContinuousMonoidHom.pow_apply] at h ⊢
    have a := congrArg (α ·.1) (tor ⟨_, torsion_of D (g := g) ((pow_eq_one_iff_left (by positivity)).1 h) cS⟩)
    have b : (α (toCl _ S g) * α (toCl _ S (D.cK g))) ^ n = 1 := (β.pow_apply n g).symm.trans (DFunLike.congr_fun e g)
    simp only [Subgroup.coe_pow, Subgroup.coe_one, map_pow, map_div, map_one, div_pow, div_eq_one] at a
    rw [pow_mul, pow_mul, sq]; nth_rw 2 [a]
    rw [← mul_pow, pow_right_comm, b, one_pow])
  have f : IsOfFinOrder (δ.comp (D.classGroupToMinusQuotient S) / α) := isOfFinOrder_iff_pow_eq_one.2 ⟨m * 2 * n, by positivity, by
    rw [div_pow, div_eq_one, ← hδ]; exact ContinuousMonoidHom.ext fun g => by simp⟩
  refine ⟨δ, fun μ h => ?_⟩
  obtain ⟨_, l⟩ := exists_isLift D.B (h.mul (LimitFieldTwists.fin_comp f (toCl _ S)))
  have l := l.mul li
  rw [zero_add, mul_assoc] at l
  rw [← div_mul_cancel (δ.comp _) α, mul_left_comm]
  exact ⟨_, l⟩

end ArtinSoluble.L.Fam.RootNumber₂
