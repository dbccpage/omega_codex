import Gln.Functoriality.SmallRank.LFunctions.EulerProductComparison.SeparationOfVariables
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.ResidueDegrees
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergLocal.UnramifiedFactors
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.Statement
open NumberField Filter
open scoped Classical Topology
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BaseChangeAndInduction.SupportCharacterSeparation
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct Polynomial
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalCoefficients.Loc (al WeilGroupRankOne.weil WeilGroupRankOne.rc WeilGroupRankOne.psi)
section alg
variable {f : ℕ} {M M' : Multiset ℂ}
theorem roots_ex (f0 : 0 < f) (γ : ℂ) : ∃ ζ α : ℂ, IsPrimitiveRoot ζ f ∧ α ^ f = γ ∧
    nthRoots f γ = (Finset.range f).val.map (ζ ^ · * α) := by
  obtain ⟨α, e⟩ := IsAlgClosed.exists_pow_nat_eq γ f0
  have := Complex.isPrimitiveRoot_exp f f0.ne'
  exact ⟨_, α, this, e, this.nthRoots_eq e⟩
def ev (M : Multiset ℂ) (X : ℂ) : ℂ := (M.map fun β => 1 - β * X).prod
theorem ev_eul (M : Multiset ℂ) (X) : (AutomorphicTensorProduct.eulerPolynomial₂ M).eval X = ev M X := by simp [AutomorphicTensorProduct.eulerPolynomial₂, ev, eval_multiset_prod]
theorem ev_bind {I : Type} (t : Multiset I) (F : I → Multiset ℂ) (X) : ev (t.bind F) X = (t.map fun i => ev (F i) X).prod := by
  simp [ev, Multiset.map_bind, Multiset.prod_bind]
theorem ev_sum {I : Type} (t : Finset I) (F : I → Multiset ℂ) (X) : ev (∑ i ∈ t, F i) X = ∏ i ∈ t, ev (F i) X :=
  ev_bind t.val F X
theorem mp_sum {I : Type} (t : Finset I) (F : I → Multiset ℂ) (g : ℂ → ℂ) :
    ((∑ i ∈ t, F i).map g).prod = ∏ i ∈ t, ((F i).map g).prod := by
  show ((t.val.bind F).map g).prod = _
  rw [Multiset.map_bind, Multiset.prod_bind]; rfl
theorem ev_map (M : Multiset ℂ) (c X) : ev (M.map (· * c)) X = ev M (c * X) := by simp [ev, mul_assoc]
theorem ev_roots (f0 : 0 < f) (M : Multiset ℂ) (X) : ev (M.bind (nthRoots f)) X = ev M (X ^ f) ∧
    ev ((M.bind (nthRoots f)).map (·⁻¹)) X = ev (M.map (·⁻¹)) (X ^ f) := by
  rw [Multiset.map_bind, ev_bind, ev_bind, ev, ev, Multiset.map_map]
  refine ⟨congrArg _ (Multiset.map_congr rfl fun γ _ => ?_), congrArg _ (Multiset.map_congr rfl fun γ _ => ?_)⟩
  all_goals obtain ⟨ζ, α, h, rfl, e⟩ := roots_ex f0 γ
  · rw [e, ← mul_pow, ← prod_root h f0, ev, Multiset.map_map]
    exact Finset.prod_congr rfl fun j _ => by simp only [Function.comp]; ring
  · rw [e, Function.comp, ← inv_pow, ← mul_pow, ← prod_root h.inv f0, ev, Multiset.map_map, Multiset.map_map]
    exact Finset.prod_congr rfl fun j _ => by simp only [Function.comp]; ring
theorem eul_roots (h : ∀ a ∈ M, a ≠ 0) : (AutomorphicTensorProduct.eulerPolynomial₂ M).roots = M.map (·⁻¹) := by
  have e : ∀ a ∈ M, 1 - C a * X = C (-a) * (X - C a⁻¹) := fun a m => by
    rw [mul_sub, ← C_mul, neg_mul, mul_inv_cancel₀ (h a m)]; simp; ring
  rw [AutomorphicTensorProduct.eulerPolynomial₂, roots_multiset_prod, Multiset.bind_map, ← Multiset.bind_singleton]
  · exact Multiset.bind_congr fun a m => by rw [e a m, roots_C_mul _ (neg_ne_zero.2 (h a m)), roots_X_sub_C]
  · intro z
    obtain ⟨a, -, e⟩ := Multiset.mem_map.1 z
    simpa using congrArg (eval 0) e
theorem eul_inj (h : ∀ a ∈ M, a ≠ 0) (h' : ∀ a ∈ M', a ≠ 0) (e : AutomorphicTensorProduct.eulerPolynomial₂ M = AutomorphicTensorProduct.eulerPolynomial₂ M') : M = M' :=
  Multiset.map_injective inv_injective ((eul_roots h).symm.trans (e ▸ eul_roots h'))
theorem tens_ne {s t : Multiset ℂ} (h : ∀ a ∈ s, a ≠ 0) (h' : ∀ a ∈ t, a ≠ 0) : ∀ a ∈ tens s t, a ≠ 0 := fun a m => by
  obtain ⟨b, mb, m⟩ := Multiset.mem_bind.1 m
  obtain ⟨c, mc, rfl⟩ := Multiset.mem_map.1 m
  exact mul_ne_zero (h b mb) (h' c mc)
theorem tens_map (s t : Multiset ℂ) (c : ℂ) : tens s (t.map (· * c)) = (tens s t).map (· * c) := by
  simp [tens, Multiset.map_bind, mul_assoc]
theorem eul_ev {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ) (X) : RankinSelbergTheory.eul α β X = ev (tens (ms α) (ms β)) X ∧
    RankinSelbergTheory.eul α⁻¹ β⁻¹ X = ev ((tens (ms α) (ms β)).map (·⁻¹)) X := by
  simp only [RankinSelbergTheory.eul, ev, tens, ms, Multiset.map_bind, Multiset.prod_bind, Multiset.map_map, Function.comp, mul_inv, Pi.inv_apply]
  exact ⟨rfl, rfl⟩
end alg
variable {k k' : Fld} [NumberField k] [NumberField k'] {h : k ≤ k'} {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} {n : ℕ}
def lq (v : AutomorphicTensorProduct.Pl k) (β : ℂ) : ℂ := Classical.epsilon fun s => (SymplecticTransfer.qv v : ℂ) ^ (-s) = β
theorem lq_spec (v : AutomorphicTensorProduct.Pl k) {β} (h : β ≠ 0) : (SymplecticTransfer.qv v : ℂ) ^ (-lq v β) = β := Classical.epsilon_spec (ex_s v h)
theorem qPow_ne_zero (v : AutomorphicTensorProduct.Pl k) (z : ℂ) : (SymplecticTransfer.qv v : ℂ) ^ z ≠ 0 := fun h => qne v ((Complex.cpow_eq_zero_iff _ _).1 h).1
theorem qPow_neg_add (v : AutomorphicTensorProduct.Pl k) (z w : ℂ) : (SymplecticTransfer.qv v : ℂ) ^ (-(z + w)) = (SymplecticTransfer.qv v : ℂ) ^ (-z) * (SymplecticTransfer.qv v : ℂ) ^ (-w) := by
  rw [neg_add, Complex.cpow_add _ _ (qne v)]
theorem qv_cpow_eq_qv_placeUnder_cpow_pow (h : k ≤ k') (w : AutomorphicTensorProduct.Pl k') (z : ℂ) : (SymplecticTransfer.qv w : ℂ) ^ z = ((SymplecticTransfer.qv (und h w : AutomorphicTensorProduct.Pl k) : ℂ) ^ z) ^ fd h w := by
  rw [qv_eq_qv_placeUnder_pow_residueDegree h w, ← zpow_natCast, AutomorphicRepresentationsGL.Lc.zpow_cpow (SymplecticTransfer.residueCard_pos₃ _), Complex.cpow_int_mul, zpow_natCast]
theorem nu_U (z) : nu (ptU h w) z = nu (ptV k (und h w)) z := MonoidHom.ext fun a => Units.ext (by
  exact (E.coe_normQuasicharacter (x := ptU h w) z a).trans ((congrArg (· ^ _) ((qc (ptU h w)).trans (qc (ptV k (und h w))).symm)).trans
    (E.coe_normQuasicharacter (x := ptV k (und h w)) z a).symm))
theorem compNorm_absValuePow (hw : und h w = v) (z) : cN h w (nu (ptV k v) z) = nu _ z := by
  subst hw; rw [← nu_U, ← absValuePow_comp_localNorm (pointUnder_le h w)]; rfl
theorem g1_U (ω : Chr (ptV k (und h w))) : g1 (ptU h w) ω = g1 (ptV k (und h w)) ω := by
  simp only [g1, tt, tate, sd, ClassFieldsTheory.H.q_eq]; rfl
theorem tateGamma_compNorm_eq_prod_nthRoots (hw : und h w = v) (i : Ine (ptV k' w).P ≤ Gal k') (n0 : nPsi (ptV k v) (ψv v) = 0)
    (n1 : nPsi (ptV k' w) (ψv w) = 0) {ω : Chr (ptV k v)} (c : Continuous ω) {γ} (g0 : γ ≠ 0) :
    g1 (ptV k' w) (cN h w ω * nu _ (lq w γ)) = ((nthRoots (fd h w) γ).map fun β => g1 (ptV k v) (ω * nu _ (lq v β))).prod := by
  subst hw
  have f0 := fd_pos h w
  have u : IsUnramifiedOfDegree (ptU h w) (ptV k' w) (fd h w) := ⟨pointUnder_le h w, fun g m => i m.1, by
    rw [ClassFieldsTheory.H.q_eq, ClassFieldsTheory.H.q_eq]; exact absNorm_eq_absNorm_placeUnder_pow₂ h w⟩
  have p := Complex.isPrimitiveRoot_exp _ f0.ne'
  rw [← lq_spec (und h w) (p.ne_zero f0.ne')] at p
  generalize lq (und h w) _ = τ at p
  rw [← compNorm_absValuePow (h := h) (w := w) rfl, ← compNorm_mul₂, p.nthRoots_eq ((qv_cpow_eq_qv_placeUnder_cpow_pow h w _).symm.trans (lq_spec w g0)), Multiset.map_map]
  refine (u.g1 (τ := τ) p n0 n1 (c.mul (nu_cont _))).trans (Finset.prod_congr rfl fun j _ => ?_)
  rw [g1_U, nu_U, Function.comp]
  congr 1
  rw [nu_eq (x := ptV k (und h w)) (z := lq (und h w) _) (z' := lq w γ + j * τ), nu_add]
  · exact MonoidHom.ext fun a => mul_assoc _ _ _
  · refine (lq_spec _ (mul_ne_zero (pow_ne_zero _ (qPow_ne_zero _ _)) (qPow_ne_zero _ _))).trans ?_
    rw [mul_comm, ← Complex.cpow_nat_mul, mul_neg]
    exact (qPow_neg_add _ _ _).symm
def InducedTensorSatakeClass (p : UnitaryCuspFormPair k) (v : AutomorphicTensorProduct.Pl k) : Multiset ℂ :=
  ∑ w ∈ ov p.le v, (tens (sat (p.a.f.loc w)) (sat (p.b.f.loc w))).bind (nthRoots (fd p.le w))
theorem eul_mu (p : UnitaryCuspFormPair k) (v) : p.eul v = AutomorphicTensorProduct.eulerPolynomial₂ (InducedTensorSatakeClass p v) := Polynomial.funext fun X => by
  rw [ev_eul, InducedTensorSatakeClass, ev_sum, UnitaryCuspFormPair.eul, eval_prod]
  exact Finset.prod_congr rfl fun w _ => by rw [expand_eval, ev_eul, (ev_roots (fd_pos _ w) _ _).1]
def Good (p : UnitaryCuspFormPair k) (v : AutomorphicTensorProduct.Pl k) : Prop := nPsi (ptV k v) (ψv v) = 0 ∧ ∀ w ∈ ov p.le v, (p.a.f.loc w).Sph ∧
  (p.b.f.loc w).Sph ∧ Ine (ptV p.K w).P ≤ Gal p.K ∧ nPsi (ptV p.K w) (ψv w) = 0 ∧ SymplecticTransfer.Unram w (ψv w)
variable (gl : Glob)
include gl
theorem sph_ae (π : Cusp k (Fin n)) (hn : 0 < n) : ∀ᶠ u in cofinite, (π.loc u).Sph := by
  by_cases e : Nonempty (AutomorphicTensorProduct.Pl k)
  · exact (gl k n π e.some hn).2.2.2.2.2.2.2.2.2.2.2.2
  · exact Eventually.of_forall fun u => (e ⟨u⟩).elim
theorem good_ae (p : UnitaryCuspFormPair k) : ∀ᶠ v in cofinite, Good p v :=
  (WeilGroupRankOne.psi.ae k).and (eventually_iff_forall_placesOver.1 ((sph_ae gl _ p.a.2).and ((sph_ae gl _ p.b.2).and
    (((ClassFieldsTheory.A.ram_ae p.K p.K).mono fun w H => H _ (ptV p.K w).ov).and ((WeilGroupRankOne.psi.ae p.K).and (RankinSelbergTheory.psi_unr p.K))))))
theorem sat_ex (π : Cusp k (Fin n)) (hn : 0 < n) (s : (π.loc v).Sph) : ∃ Z : Multiset ℂ,
    sat (π.loc v) = Z.map (fun z => (SymplecticTransfer.qv v : ℂ) ^ (-z)) ∧ supp (localComponentClass π v) = Z.map fun z => ch (nu _ z) :=
  ((gl k n π v hn).2.2.2.2.2.2.2.2.2.1 s).2
theorem sat_ne (π : Cusp k (Fin n)) (hn : 0 < n) (s : (π.loc v).Sph) : ∀ a ∈ sat (π.loc v), a ≠ 0 := by
  obtain ⟨Z, e, -⟩ := sat_ex gl π hn s
  rw [e]; exact Multiset.forall_mem_map_iff.2 fun z _ => qPow_ne_zero _ _
theorem sat_tw (π : Cusp k (Fin n)) (hn : 0 < n) (η : Hecke k) (s : (π.loc v).Sph) (s' : ((π.tw η).loc v).Sph) :
    sat ((π.tw η).loc v) = (sat (π.loc v)).map (· * (η.loc v (SymplecticTransfer.unif v) : ℂ)) := by
  obtain ⟨Z, e, a⟩ := sat_ex gl π hn s
  obtain ⟨Z', e', a'⟩ := sat_ex gl (π.tw η) hn s'
  obtain ⟨-, -, -, d, -, -, -, t, -⟩ := gl k n π v hn
  have c : Continuous (lch η v) := η.loc_cont v
  rw [(t η).1, supp_tw c (hn.trans_eq d.symm), a] at a'
  have := congrArg (Multiset.map fun a => (cc a (SymplecticTransfer.unif v) : ℂ)) a'
  simp only [Multiset.map_map, Function.comp, twist_charClass, centralChar_charClass (nu_cont _)] at this
  rw [e, e', Multiset.map_map]
  refine ((Multiset.map_congr rfl fun z _ => (nu_unif (x := ptV k v) z)).symm.trans this.symm).trans
    (Multiset.map_congr rfl fun z _ => ?_)
  rw [centralChar_charClass (χ := lch η v * nu _ z) (c.mul (nu_cont _))]
  exact (mul_comm _ _).trans (congrArg (· * _) (nu_unif (x := ptV k v) z))
variable {p : UnitaryCuspFormPair k} (G : Good p v)
include G
theorem mu_ne : ∀ β ∈ InducedTensorSatakeClass p v, β ≠ 0 := fun β m => by
  obtain ⟨w, hw, m⟩ := Multiset.mem_sum.1 m
  obtain ⟨γ, g, m⟩ := Multiset.mem_bind.1 m
  rintro rfl
  have := (mem_nthRoots (fd_pos _ w)).1 m
  rw [zero_pow (fd_pos _ w).ne'] at this
  exact tens_ne (sat_ne gl _ p.a.2 (G.2 w hw).1) (sat_ne gl _ p.b.2 (G.2 w hw).2.1) γ g this.symm
theorem gam_good {χ : Chr (ptV k v)} (c : Continuous χ) :
    MeromorphicEq (p.gam v χ) fun s => ((InducedTensorSatakeClass p v).map fun β => g1 _ (χ * nu _ s * nu _ (lq v β))).prod := by
  refine MeromorphicEq.trans (g := fun s => ∏ w ∈ ov p.le v, multisetGammaFactor (supp (localComponentClass p.a.f w)) (supp (tw (cN p.le w χ) (localComponentClass p.b.f w))) (ψv w) s)
    (MeromorphicEq.prod _ fun w hw => ?_) (MeromorphicEq.of_eq fun s => ?_)
  · obtain ⟨-, -, g, d, a, -⟩ := gl _ _ p.a.f w p.a.2
    obtain ⟨-, -, -, d', a', -⟩ := gl _ _ p.b.f w p.b.2
    have c' := continuous_compNorm (mem_placesOver₆.1 hw) c
    exact gam_supp g (p.a.2.trans_eq d.symm) (by rw [rank_class_twist c', d']; exact p.b.2) a (a'.tw c')
  rw [InducedTensorSatakeClass, mp_sum]
  refine Finset.prod_congr rfl fun w hw => ?_
  obtain ⟨sa, sb, i, n1, -⟩ := G.2 w hw
  have e := mem_placesOver₆.1 hw
  have c' := continuous_compNorm e c
  obtain ⟨Z, e1, a⟩ := sat_ex gl _ p.a.2 sa
  obtain ⟨Z', e2, a'⟩ := sat_ex gl _ p.b.2 sb
  rw [supp_tw c' (p.b.2.trans_eq (gl _ _ p.b.f w p.b.2).2.2.2.1.symm), a, a', e1, e2]
  simp only [multisetGammaFactor, tens, Multiset.map_bind, Multiset.prod_bind, Multiset.map_map, Function.comp, twist_charClass]
  refine congrArg _ (Multiset.map_congr rfl fun z _ => congrArg _ (Multiset.map_congr rfl fun z' _ => ?_))
  have g0 := mul_ne_zero (qPow_ne_zero w (-z)) (qPow_ne_zero w (-z'))
  rw [← tateGamma_compNorm_eq_prod_nthRoots e i G.1 n1 (c.mul (nu_cont _)) g0, gamma_charClass_charClass (nu_cont _) (c'.mul (nu_cont _)), compNorm_mul₂, compNorm_absValuePow e,
    nu_eq (x := ptV p.K w) (z := lq _ _) (z' := z + z') ((lq_spec w g0).trans (qPow_neg_add _ _ _).symm), nu_add]
  congr 1
  exact MonoidHom.ext fun a => by simp only [MonoidHom.mul_apply]; ac_rfl
end BaseChangeAndInduction.SupportCharacterSeparation
