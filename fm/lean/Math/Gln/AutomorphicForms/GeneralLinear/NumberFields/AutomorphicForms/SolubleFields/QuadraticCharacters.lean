import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.InductionLemmas
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.RationalField.QuadraticInduction
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.RationalField.QuadraticExtensions
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.RootPowerSums

open NumberField Filter Complex RamanujanSelberg
open scoped Classical ComplexConjugate
noncomputable section
namespace GeneralLinearForms.OneLevel.RealField
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Soluble
open GeneralLinearForms.Local (lr)
open GeneralLinearForms.GoodFieldModel (GoodField)
open Module (finrank)
open GeneralLinearForms.Descent GeneralLinearForms.Main.Top GeneralLinearForms.NoTransfers GeneralLinearForms.Cuspidal.Mem GeneralLinearForms.LanglandsGroupStatements.Pair
open GeneralLinearForms.WhittakerExponentBound (ind)
open GeneralLinearForms.ProductsFromTransfers (HasResidueDegreeOne)
variable {k E : Type} [Field k] [NumberField k] [Field E] [NumberField E] [Algebra k E] {D : ℤ} {γ : Sys k}

abbrev η (k : Type) [Field k] [NumberField k] (D : ℤ) : Pl k → ℂ := fun v => (jac D v : ℂ)

theorem exists_cuspidal_quadraticCharacter (h : D ≠ 0) : ∃ S, IsUnimodularCuspidalOff S (ch (η k D)) ∧ ∀ v, jac D v = 1 → v ∉ S := by
  have m0 : D.natAbs ≠ 0 := by omega
  have : NeZero D.natAbs := ⟨m0⟩
  obtain ⟨χ, hχ⟩ := exists_jacobi m0
  obtain ⟨S, hS, -⟩ := number_field_places_third_quadratic_statement k (D.natAbs : 𝓞 k) (Nat.cast_ne_zero.2 m0)
  obtain ⟨f, hf⟩ := every_place_dirichlet_statement k _ χ S m0 fun v hv h => hv ((hS v).2 h)
  simp only [hχ] at hf
  obtain ⟨η, -, -, hv⟩ := (adelic_analysis_character_statement k).1 f
  refine ⟨S, ⟨⟨f, hf⟩, fun v n z hz => by simpa [ch, Multiset.mem_singleton.1 hz] using! (hv v _ (hf v n)).2⟩, fun u hu c => ?_⟩
  have co : (Ideal.absNorm u.asIdeal).Coprime D.natAbs := by_contra fun c => by
    rw [jac, jacobiSym.eq_zero_iff_not_coprime.2 (by rwa [Int.gcd_natCast_natCast])] at hu
    omega
  obtain ⟨a, b, e⟩ : IsCoprime _ _ := co.cast (R := 𝓞 k)
  exact u.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (e ▸ add_mem (Ideal.mul_mem_left _ _ (Ideal.absNorm_mem _)) (Ideal.mul_mem_left _ _ ((hS u).1 c))))

theorem bd_η (D : ℤ) : Bd (η k D) := ⟨1, Ind.jac_le D⟩

theorem orth {d : ℕ → ℕ} (inj : d.Injective) (h : ∀ i, (d i).Prime ∧ d i % 8 = 7) : Orth fun i => η k (-d i) := by
  refine ⟨⟨1, fun j => .of_forall (Ind.jac_le _)⟩, fun i => ?_⟩
  obtain ⟨⟨M, hM⟩, A, -⟩ := s_lim ℚ
  have B := bounded_pushforward (K := ℚ) (bd_η (k := k) (-d i))
  have t := (s_null ℚ M _ _ (A M hM) (Ind.orth inj h) B).eventually_ne zero_ne_one
  rw [← Nat.cofinite_eq_atTop] at t
  refine Set.Finite.subset t fun j hj ne => hj ?_
  have a := (h i).2
  have b := (h j).2
  obtain ⟨S, hS, -⟩ := exists_cuspidal_quadraticCharacter (k := k) (D := -d i) (by omega)
  obtain ⟨T, hT, -⟩ := exists_cuspidal_quadraticCharacter (k := k) (D := -d j) (by omega)
  have := (hS.mono Finset.subset_union_left).ip (auxiliary_assembly_step_holds k) (hT.mono (Finset.subset_union_right (s₁ := S)))
  rw [trace_rankOneSystem, trace_rankOneSystem] at this
  split_ifs at this
  · have bd := bounded_mul_conj (bd_η (k := k) (-d i)) (bd_η (-d j))
    refine absurd (Eq.trans (congrArg M (funext fun p => ?_)) ((A M hM).mn _ _ (bounded_pushforward bd) ((mean_pushforward_iff (K := ℚ) bd 1).2 this))) ne
    simp only [pf, Pi.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    split_ifs with o
    · simp [η, IndLaw.jac_up (k := ℚ) _ v, mem_fib.1 hv, show v.asIdeal.inertiaDeg (𝓞 ℚ) = 1 from o, mul_comm]
    · simp
  · exact this

theorem tr_ind_res (h : D ≠ 0) (law : Law k E D) (γ : Sys k) : ∀ᶠ v in cofinite, tr (ind E (res E γ) : Sys k) v = (1 + η k D v) * tr γ v := by
  obtain ⟨S, hS, -⟩ := exists_cuspidal_quadraticCharacter (k := k) h
  filter_upwards [ev_notMem S] with v hv
  have j0 : jac D v ≠ 0 := fun c => by simpa [η, c] using hS.2 v hv _ (Multiset.mem_singleton_self _)
  rw [trace_automorphicInduction_baseChange, Pi.mul_apply, mul_comm, trace_automorphicInduction, trace_rankOneSystem, pf]
  congr 1
  obtain j | j : jac D v = 1 ∨ jac D v = -1 := (jacobiSym.trichotomy _ _).resolve_left j0
  · have sp := fun w hw => law.splits j w (mem_fib.1 hw)
    have s : ∑ w ∈ fib E v, _ = _ := (s_GodementJacquet_St_fib k E v).choose_spec.2.1
    rw [Finset.sum_congr rfl fun w hw => by rw [(sp w hw).1, (sp w hw).2], law.1, Finset.sum_const, smul_eq_mul, mul_one, mul_one] at s
    rw [Finset.sum_congr rfl fun w hw => ite_eq_left (show HasResidueDegreeOne k w from (sp w hw).2)]
    simp [η, j, s]; norm_num
  · rw [Finset.sum_eq_zero fun w hw => ite_eq_right fun o => ?_]
    · simp [η, j]
    obtain rfl := mem_fib.1 hw
    have := (law.2 w j0).2.1 o
    omega

theorem lr_two (h : IsWeaklyAutomorphic γ) : ∀ᶠ v in cofinite, ∀ S e, IsUnimodularCuspidalOff S (ch e) → v ∉ S → e v = 1 → lr (γ + tw γ e) v = 2 • γ v := by
  obtain ⟨T, r, c, a, b⟩ := id h |>.fam
  choose f hf using fun i => (a i).1
  filter_upwards [ev_notMem T] with v hv S e he vS e1
  obtain ⟨θ, hθ⟩ := he.1
  choose g hg using fun i => twists_and_conjugates_twist k (f i) θ (hθ v vS).1.symm
  have s1 : ∀ u ∉ T, RealIsobaricSum.HasIsobaricSatakeParameters ⟨r, f, 0⟩ u (γ u) := fun u hu => (Local.LocalInverseRoots.sat_iff fun _ => rfl).2 ⟨_, fun i => hf i u hu, b u hu⟩
  have s2 : ∀ u ∉ T, u ∉ S → RealIsobaricSum.HasIsobaricSatakeParameters ⟨r, g, 0⟩ u (tw γ e u) := fun u hu us => (Local.LocalInverseRoots.sat_iff fun _ => rfl).2
    ⟨_, fun i => hg i u _ _ (hf i u hu) (hθ u us), by rw [tw, b u hu]; exact map_sum (Multiset.mapAddMonoidHom _) ..⟩
  rw [(api k).add.2 _ _ h (Ind.weaklyAutomorphic_twist₂ he h), Pi.add_apply, ((api k).sat _ _ ⟨fun _ => rfl, (ev_notMem T).mono s1⟩).2 v _ (s1 v hv),
    ((api k).sat _ _ ⟨fun _ => rfl, ((ev_notMem T).and (ev_notMem S)).mono fun u h => s2 u h.1 h.2⟩).2 v _ (s2 v hv vS)]
  simp [tw, e1, two_nsmul]

theorem lr_ind (b : WeakInduction k E) {δ : Sys E} (h : IsWeaklyAutomorphic δ) : lr (ind E δ : Sys k) = ind E (lr δ) := by
  obtain ⟨S, r, c, hc, e⟩ := h.fam
  have e : δ =ᶠ[cofinite] ∑ i, c i := (ev_notMem S).mono fun w hw => by rw [e w hw, Finset.sum_apply]
  rw [(api k).congr _ _ (automorphicInduction_congr e), (api E).congr _ _ e, Cuspidal.automorphicInduction, ind_sum, RootPowerSums.lr_sum (api k) _ _ fun i => weaklyAutomorphic_ind_of_weakInduction b (hc i).wa,
    RootPowerSums.lr_sum (api E) _ _ fun i => (hc i).wa, ind_sum]
  exact Finset.sum_congr rfl fun i _ => GoodFieldModel.s_lrInd k E _ S _ (hc i).1.choose_spec (weaklyAutomorphic_ind_of_weakInduction b (hc i).wa)

theorem field (h : ¬ IsTotallyComplex k) {d : ℕ} (d8 : d % 8 = 7) : ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra k E), IsTotallyComplex E ∧ Law k E (-d) := by
  obtain ⟨E, _, _, _, x, q⟩ := exists_quad (k := k) (D := -d) fun ⟨y, e⟩ => h (complex_of (x := y) (by rw [e, sq]) (by omega))
  exact ⟨E, _, ‹_›, _, complex_of q.2.1 (by omega), s_law k E _ x (by omega) q.1 q.2.1 q.2.2⟩

theorem galois (h : finrank k E = 2) : IsGalois k E :=
  have : Algebra.IsQuadraticExtension k E := { finrank_eq_two' := h }
  inferInstance

end GeneralLinearForms.OneLevel.RealField
