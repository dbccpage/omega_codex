import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part57
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part26
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part11
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part02.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Extensions.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OrbifoldSurfaceGroups.PermutationOfCusps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.LocallyConstantModule

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Filter ProPGrothendieck.CurveTowers.F Multiplicative ProPGrothendieck.MeasureValuedCocycles AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions
open ProPGrothendieck.CurveTowers.A.P (Su)
open ProPGrothendieck.CurveTowers.T.K (ClassKillsSubgroup)
variable {p : ℕ} [hp : Fact p.Prime]
open AbsoluteGrothendieck.SecondMomentDistributions.MM AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.H2 AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ in
theorem exists_continuous_transfer_eq_of_dvd {G : Type} [Group G] [TopologicalSpace G] [Pf G] {c : ℤ_[p]} (hP : ProP p G) {g : ℕ} {A B : Fin g → (⊤ : Subgroup G)} (S : SurfSys p ⊤ g A B) (N : Subgroup G) [N.FiniteIndex] (hN : IsOpen (N : Set G))
    {χ η : G → ℤ_[p]} (hχ : IsHom p ⊤ χ) (hη : IsHom p ⊤ η) (hk : ∀ d, d ∈ N ↔ c ∣ χ d) (hd : c ∣ SecondMomentModules.om p A B η χ) :
    ∃ l : N →* Multiplicative ℤ_[p], Continuous l ∧ ∀ d, (l.transfer d).toAdd = η d := by
  classical
  have : N.Normal := ⟨fun n hn q => by rw [hk, IR.additive_on_subgroup_conj_eq hχ.2 trivial trivial, ← hk]; exact hn⟩
  have := N.fintypeQuotientOfFiniteIndex
  obtain ⟨h, a, b, S', e⟩ := IR.exists_system_form_eq_index_mul hP S N hN
  obtain ⟨π, hπ, he⟩ := u0_h2_dual p S
  obtain ⟨s, -, hs⟩ := exists_coords_eq_of_dual_homs p isOpen_univ π hπ he (Sum.elim (fun i => -η (B i)) fun i => η (A i))
  have ks : ∀ m, IsHom p ⊤ m → m s = SecondMomentModules.om p A B η m := fun m hm => by
    rw [u0_h2_rep p S hπ he hm s trivial, Fintype.sum_sum_type, SecondMomentModules.om, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hs, Sum.elim_inl, Sum.elim_inr]; ring
  obtain ⟨l, hl, kl⟩ := u0_h2_orthExists p S' (y := s) (by rw [hk, ks _ hχ]; exact hd)
  let L : N →* Multiplicative ℤ_[p] := .mk' (fun d => ofAdd (l d)) fun x y => congrArg ofAdd (hl.2 _ x.2 _ y.2)
  have cL : Continuous L := continuous_ofAdd.comp hl.1.domRestrict
  obtain ⟨τ, hτ⟩ := exists_transfer_eq_prod_conjNormal (A := Multiplicative ℤ_[p]) N
  have cT : Continuous L.transfer := by
    have c' : ContinuousOn L.transfer N := continuousOn_iff_continuous_domRestrict.2 ((continuous_finsetProd _ fun q _ =>
      cL.comp (Continuous.subtype_mk (f := fun s : N => τ q * s * (τ q)⁻¹) (by fun_prop) _)).congr fun s => (hτ L s).symm)
    exact continuous_of_continuousAt_one _ (c'.continuousAt (hN.mem_nhds N.one_mem))
  have hT := isHom_top_toAdd_of_continuous cT
  have key : ∀ m, IsHom p ⊤ m → SecondMomentModules.om p A B (fun d => (L.transfer d).toAdd) m = SecondMomentModules.om p A B η m := fun m hm => by
    have k : SecondMomentModules.om p a b (fun d => (L.transfer d).toAdd) m = ∑ q, SecondMomentModules.om p (MulAut.conjNormal (τ q) ∘ a) (MulAut.conjNormal (τ q) ∘ b) l m := by
      simp only [SecondMomentModules.om, hτ, toAdd_prod, Finset.sum_mul, ← Finset.sum_sub_distrib, Function.comp, MulAut.conjNormal_apply, IR.additive_on_subgroup_conj_eq hm.2 trivial trivial]
      exact Finset.sum_comm
    simp only [form_conjNormal_comp_eq S S' e _ hl (h2_hom_restrict p hm), kl _ (h2_hom_restrict p hm), Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card] at k
    rw [e _ _ hT hm, ks m hm] at k
    exact mul_left_cancel₀ (Nat.cast_ne_zero.2 Subgroup.FiniteIndex.index_ne_zero) k
  refine ⟨L, cL, fun d => isHom_ext_of_isAbelianPPowerBasis p (gen_of_surf p S) hT hη (fun j => ?_) d trivial⟩
  have k := key _ (hπ j.swap)
  have h1 : ∀ j i, π j (A i) = if .inl i = j then 1 else 0 := fun j i => he j (.inl i)
  have h2 : ∀ j i, π j (B i) = if .inr i = j then 1 else 0 := fun j i => he j (.inr i)
  cases j <;> simpa [SecondMomentModules.om, h1, h2] using k
theorem transfer_congr_of_subgroup_eq {G A : Type} [Group G] [CommGroup A] {H H' : Subgroup G} [H.FiniteIndex] [H'.FiniteIndex] (e : H = H') (φ : H →* A) (ψ : H' →* A) (h : ∀ x m m', φ ⟨x, m⟩ = ψ ⟨x, m'⟩) : φ.transfer = ψ.transfer := by
  subst e; rw [show φ = ψ from MonoidHom.ext fun x => h x x.2 x.2]
variable {Y : Su p}
theorem mem_Lk_iff_pow_dvd {B : Subgroup Y.Q} {χ : B →* Multiplicative ℤ_[p]} {k : ℕ} {d : B} : d.1 ∈ CurveTowers.T.B.CharacterLevelSubgroup₂ χ k ↔ (p : ℤ_[p]) ^ k ∣ (χ d).toAdd := (Subgroup.mem_map_iff_mem B.subtype_injective).trans Ideal.mem_span_singleton
theorem exists_Kl_Kf_and_Nm {γ r : ℕ} (S : CuspidalExtension.ProPSurfaceGroup p (γ + 2) (r + 1) Y.Q) (B : OpenSubgroup Y.Q) : ∃ (g : ℕ) (a b : Fin g → B.toSubgroup), ∀ (χ η : B.toSubgroup →* Multiplicative ℤ_[p]) k, ClassKillsSubgroup (Kf S B ∅ 0) χ → ClassKillsSubgroup (Kf S B ∅ 0) η →
    (p : ℤ_[p]) ^ k ∣ ∑ i, ((η (a i)).toAdd * (χ (b i)).toAdd - (η (b i)).toAdd * (χ (a i)).toAdd) → ∃ l : CurveTowers.T.B.CharacterLevelSubgroup₂ χ k →* _, ClassKillsSubgroup (Kf S B ∅ 0) l ∧ NormCongruentModulo η l 0 := by
  obtain ⟨g, n, T, i, q, e, u, v, cs, -, -, -, key⟩ := gr_cs S B 1
  obtain ⟨le, nm⟩ := gr_nm S B ∅ 0
  have : CompactSpace B.toSubgroup := isCompact_iff_compactSpace.1 B.isClosed.isCompact
  have : Pf B.toSubgroup := {}
  have cK : IsClosed (((Kf S B ∅ 0).subgroupOf B : Subgroup B.toSubgroup) : Set B.toSubgroup) := (Subgroup.isClosed_topologicalClosure _).preimage continuous_subtype_val
  have := SO.V.profinite_quo _ cK
  let φ : B.toSubgroup →ₜ* B.toSubgroup ⧸ (Kf S B ∅ 0).subgroupOf B := ⟨QuotientGroup.mk' ((Kf S B ∅ 0).subgroupOf B), continuous_quot_mk⟩
  have φs : Function.Surjective φ := QuotientGroup.mk_surjective
  have φk : ∀ d, φ d = 1 ↔ d.1 ∈ Kf S B ∅ 0 := fun d => QuotientGroup.eq_one_iff d
  have t1 : ∀ b, φ (T.c b (ofAdd 1)) = 1 := fun b => by
    have := (φk (v b * T.c b (ofAdd (u b * ↑(u b)⁻¹)) * (v b)⁻¹)).2 (Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨SetLike.coe_mem _, i b, q b, _, by simp [CuspIsIndexedIn], by rw [← key, pow_zero, ite_self, pow_one]⟩))
    rwa [Units.mul_inv, map_mul, map_mul, map_inv, conj_eq_one_iff] at this
  obtain ⟨T', ta, tb, -⟩ := OrbifoldSurfaceGroup.orbifoldQuotientLemma1_holds p _ _ _ _ T φ 1 0 .ofIsEmpty ⟨φs, subset_antisymm (fun d m => (Subgroup.mem_map_iff_mem B.toSubgroup.subtype_injective).1 (Subgroup.topologicalClosure_minimal _ (t := (Subgroup.normalClosure (Set.range fun i => T.c i (ofAdd 1))).topologicalClosure.map B.toSubgroup.subtype) ((Subgroup.closure_le _).2 (by
      rintro d ⟨m, j, x, s, -, o⟩
      obtain ⟨b, w, y, -, -, -, z⟩ := gr_dn ∅ cs key ⟨d, m⟩ j x s.toAdd (by simpa using o)
      refine ⟨⟨d, m⟩, z ▸ (Subgroup.is_normal_topologicalClosure _).conj_mem _ (PadicInt.denseRange_natCast.induction_on (p := fun z => T.c b (ofAdd z) ∈ (Subgroup.normalClosure (Set.range fun i => T.c i (ofAdd 1))).topologicalClosure) _ (isClosed_closure.preimage (f := fun z => T.c b (ofAdd z)) (by fun_prop)) fun k => ?_) w, rfl⟩
      rw [← nsmul_one, ofAdd_nsmul, map_pow]; exact pow_mem (Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure (Set.mem_range_self b))) k)) (B.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_closure) ((φk d).1 m)))
    (closure_minimal (Subgroup.normalClosure_le_normal (N := φ.toMonoidHom.ker) (Set.range_subset_iff.2 t1)) (isClosed_singleton.preimage φ.continuous))⟩ (·.elim0) fun b _ => t1 b
  refine ⟨_, T.a, T.b, fun χ η k kχ kη dv => ?_⟩
  obtain ⟨χ', c1, e1⟩ := CurveSurfaceGroup.as_lift φ.toMonoidHom χ φ.continuous φs kχ.2.1 fun d o => kχ.2.2 d ((φk d).1 o)
  obtain ⟨η', c2, e2⟩ := CurveSurfaceGroup.as_lift φ.toMonoidHom η φ.continuous φs kη.2.1 fun d o => kη.2.2 d ((φk d).1 o)
  let N := (Ideal.span {(p : ℤ_[p]) ^ k}).toAddSubgroup.toSubgroup.comap χ'
  have mN : ∀ d, d ∈ N ↔ (p : ℤ_[p]) ^ k ∣ (χ' d).toAdd := fun d => Ideal.mem_span_singleton
  have oN : IsOpen (SetLike.coe N) := by
    convert ((isLocallyConstant_toZModPow₉ k).comp_continuous (f := fun d => (χ' d).toAdd) c1).isOpen_fiber 0 using 1
    exact Set.ext fun d => (SetLike.ext_iff.1 (PadicInt.ker_toZModPow k) _).symm
  have := N.quotient_finite_of_isOpen oN
  have := N.finiteIndex_of_finite_quotient
  obtain ⟨l, cl, tl⟩ := exists_continuous_transfer_eq_of_dvd (fun U o _ => T'.pro ⟨U, o⟩) (CuspidalExtension.xz_sys T' ⊤ Subgroup.topEquiv.symm (continuous_id.subtype_mk _) continuous_subtype_val (by omega)) N oN (isHom_top_toAdd_of_continuous c1) (isHom_top_toAdd_of_continuous c2) mN (by simp only [← e1, ← e2] at dv; rw [ta, tb]; exact dv)
  have h : CurveTowers.T.B.CharacterLevelSubgroup₂ χ k ≤ B.toSubgroup := Subgroup.map_subtype_le _
  have E : (CurveTowers.T.B.CharacterLevelSubgroup₂ χ k).subgroupOf B.toSubgroup = N.comap φ.toMonoidHom := Subgroup.ext fun d => mem_Lk_iff_pow_dvd.trans (by rw [← e1]; exact (mN _).symm)
  have : (N.comap φ.toMonoidHom).FiniteIndex := ⟨(N.index_comap_of_surjective φs).trans_ne this.1⟩
  have : ((CurveTowers.T.B.CharacterLevelSubgroup₂ χ k).subgroupOf B.toSubgroup).FiniteIndex := E ▸ this
  refine ⟨l.comp ((φ.toMonoidHom.comp (Subgroup.inclusion h)).codRestrict N fun d => (SetLike.ext_iff.1 E ⟨d, h d.2⟩).1 d.2), ⟨fun d m => (mem_Lk_iff_pow_dvd (d := ⟨d, le m⟩)).2 (by simp [kχ.2.2 ⟨d, le m⟩ m]), cl.comp ((φ.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _),
    fun d m => (congrArg l (Subtype.ext ((φk _).2 m))).trans l.map_one⟩, h, this, fun d => ?_⟩
  rw [transfer_congr_of_subgroup_eq E _ (l.comp (φ.toMonoidHom.subgroupComap N)) fun _ _ _ => rfl, transfer_comp_subgroupComap₃ _ φs, tl, e2, sub_self]
omit hp in
theorem nr_two : ForAllSurfaceGroupSubgroups fun _ _ Y _ _ S _ B => ∀ e : B →* _, HasUnitResiduesAt S ∅ e → ∀ τ s σ k, PairingIsUnit S τ s σ → ∃ (a : ℕ) (l : CurveTowers.T.B.CharacterLevelSubgroup₂ τ k →* _), HasUnitResiduesAt S ∅ l ∧ NormCongruentModulo (e * s ^ a) l 0 := by
  classical
  intro p hp Y γ r S t re B e ⟨ke, _⟩ τ s σ k ⟨⟨kτ, _⟩, ⟨ks, _⟩, s1, n⟩
  obtain ⟨γ, rfl⟩ := Nat.exists_eq_add_of_le' re.1
  obtain ⟨g, a, b, H⟩ := exists_Kl_Kf_and_Nm S B
  obtain ⟨u, hu⟩ : IsUnit (∑ i, ((τ (a i)).toAdd * (s (b i)).toAdd - (τ (b i)).toAdd * (s (a i)).toAdd)) := by_contra fun o => n (by
    obtain ⟨l, kl, h, _, tl⟩ := H s τ 1 ks kτ (by rwa [pow_one, ← PadicInt.norm_lt_one_iff_dvd, ← PadicInt.not_isUnit_iff])
    have : ((CurveTowers.T.B.CharacterLevelSubgroup₂ s 1).subgroupOf B.toSubgroup).Normal := ⟨fun d m q => (mem_Lk_iff_pow_dvd (χ := s) (k := 1) (d := q * d * q⁻¹)).2 (by simpa using mem_Lk_iff_pow_dvd.1 m)⟩
    have cj : ∀ (q : B.toSubgroup), ∀ d ∈ CurveTowers.T.B.CharacterLevelSubgroup₂ s 1, q.1⁻¹ * d * q ∈ CurveTowers.T.B.CharacterLevelSubgroup₂ s 1 := fun q d m => this.conj_mem' ⟨d, h m⟩ m q
    obtain ⟨L, hL⟩ : ∃ L : Y.Q → ℤ_[p], ∀ d : CurveTowers.T.B.CharacterLevelSubgroup₂ s 1, L d = (l d).toAdd := ⟨Subtype.val.extend _ 0, Subtype.val_injective.extend_apply _ _⟩
    have cL : ContinuousOn L (CurveTowers.T.B.CharacterLevelSubgroup₂ s 1) := continuousOn_iff_continuous_domRestrict.2 ((continuous_toAdd.comp kl.2.1).congr fun d => (hL d).symm)
    have aL : ∀ x ∈ CurveTowers.T.B.CharacterLevelSubgroup₂ s 1, ∀ y ∈ CurveTowers.T.B.CharacterLevelSubgroup₂ s 1, L (x * y) = L x + L y := fun x m y m' => (hL (⟨x, m⟩ * ⟨y, m'⟩)).trans (by rw [map_mul, toAdd_mul, ← hL, ← hL])
    refine ⟨fun d => -∑ i ∈ Finset.range p, i * L ((σ ^ i).1⁻¹ * d * (σ ^ i).1), ⟨kl.1, ⟨(continuousOn_finsetSum _ fun i _ => continuousOn_const.mul (cL.comp (by fun_prop) (cj _))).neg, fun x m y m' => ?_⟩, fun d m => neg_eq_zero.2 (Finset.sum_eq_zero fun i _ => ?_)⟩, fun d m => ?_⟩
    · rw [← neg_add, ← Finset.sum_add_distrib]
      exact congrArg _ (Finset.sum_congr rfl fun i _ => by rw [← mul_add, ← aL _ (cj _ x m) _ (cj _ y m')]; congr 2; group)
    · rw [hL ⟨_, cj _ d (kl.1 m)⟩, kl.2.2 ⟨_, cj _ d (kl.1 m)⟩ ((gr_nm S B ∅ 0).2.conj_mem' ⟨d, ke.1 m⟩ m (σ ^ i)), toAdd_one, mul_zero]
    have sp : ∀ i : ℕ, (s (σ ^ i)).toAdd = i := fun i => by simp [s1]
    have tr := sub_eq_zero.1 (zero_dvd_iff.1 (tl d))
    rw [show d = (⟨d, m⟩ : (CurveTowers.T.B.CharacterLevelSubgroup₂ s 1).subgroupOf B.toSubgroup) from rfl, C.transfer_eq_prod_conjNormal _ (fun i : Fin p => σ ^ i.1) ⟨fun i j o => Fin.ext (Nat.ModEq.eq_of_lt_of_lt (Nat.modEq_iff_dvd.2 (by
      have := (mem_Lk_iff_pow_dvd (χ := s) (k := 1) (d := (σ ^ i.1)⁻¹ * σ ^ j.1)).1 (QuotientGroup.eq.1 o :)
      rw [map_mul, map_inv, toAdd_mul, toAdd_inv, sp, sp, neg_add_eq_sub] at this
      simpa using (PadicInt.pow_p_dvd_int_iff 1 (j - i : ℤ)).1 (by exact_mod_cast this))) i.2 j.2), QuotientGroup.mk_surjective.forall.2 fun x => ⟨⟨_, ((s x).toAdd.appr_lt 1).trans_eq (pow_one p)⟩, QuotientGroup.eq.2 ((mem_Lk_iff_pow_dvd (χ := s) (k := 1) (d := (σ ^ (s x).toAdd.appr 1)⁻¹ * x)).2 (by
      rw [map_mul, map_inv, toAdd_mul, toAdd_inv, sp, neg_add_eq_sub]; exact Ideal.mem_span_singleton.1 (PadicInt.appr_spec 1 _)))⟩⟩, toAdd_prod] at tr
    obtain ⟨f, hf⟩ : ∃ f : ℕ → ℤ_[p], ∀ i, L ((σ ^ i).1⁻¹ * d * (σ ^ i).1) = f i := ⟨_, fun _ => rfl⟩
    replace tr : ∑ i ∈ Finset.range p, f i = (τ d).toAdd := ((Fin.sum_univ_eq_sum_range f p).symm.trans (Finset.sum_congr rfl fun i _ => (hf i).symm.trans ((hL ⟨_, cj _ d m⟩).trans (congrArg (fun x => (l x).toAdd) (Subtype.ext (congrArg (fun t : B.toSubgroup => ((σ ^ i.1)⁻¹ * d * t).1) (inv_inv _).symm)))))).trans tr
    have mp : (σ ^ p).1 ∈ CurveTowers.T.B.CharacterLevelSubgroup₂ s 1 := mem_Lk_iff_pow_dvd.2 (by rw [sp, pow_one])
    have f0 : f p = f 0 := by
      have := aL _ mp _ (cj (σ ^ p) d m)
      rw [← mul_assoc, mul_inv_cancel_left, aL _ m _ mp, hf, add_comm, add_right_inj] at this
      rw [← this, ← hf]; simp
    have f1 : ∀ i, L ((σ ^ i).1⁻¹ * (σ.1⁻¹ * d * σ) * (σ ^ i).1) = f (i + 1) := fun i => (congrArg L (by rw [pow_succ', Subgroup.coe_mul]; group)).trans (hf _)
    have a1 := (Finset.sum_range_succ' (fun i => i * f i) p).symm.trans (Finset.sum_range_succ _ p)
    have a2 := (Finset.sum_range_succ' f p).symm.trans (Finset.sum_range_succ _ p)
    simp only [Nat.cast_succ, add_mul, one_mul, Finset.sum_add_distrib, Nat.cast_zero] at a1
    simp only [f1, hf]
    exact ⟨-f p, by linear_combination tr - a1 + a2 + f0⟩)
  obtain ⟨x, hx⟩ : ∃ x, x = ∑ i, ((e (a i)).toAdd * (τ (b i)).toAdd - (e (b i)).toAdd * (τ (a i)).toAdd) := ⟨_, rfl⟩
  obtain ⟨l, kl, nl⟩ := H τ (e * s ^ (x * ↑u⁻¹).appr k) k kτ ⟨ke.1, ke.2.1.mul (ks.2.1.pow _), fun d m => by simp [ke.2.2 d m, ks.2.2 d m]⟩ (by
    convert (Ideal.mem_span_singleton.1 (PadicInt.appr_spec k (x * u⁻¹.1))).mul_right u.1 using 1
    rw [sub_mul, Units.inv_mul_cancel_right, hu, Finset.mul_sum]
    generalize (x * ↑u⁻¹).appr k = m
    rw [hx, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp; ring)
  have : Kf S (CurveTowers.T.B.CharacterLevelSubgroup₂ τ k) ∅ 0 ≤ Kf S B ∅ 0 := Subgroup.topologicalClosure_mono (Subgroup.closure_mono fun d ⟨m, i, q, x, _, o⟩ => ⟨Subgroup.map_subtype_le _ m, i, q, x, by simp [CuspIsIndexedIn], o⟩)
  exact ⟨_, l, ⟨⟨this.trans kl.1, kl.2.1, fun d m => kl.2.2 d (this m)⟩, by simp⟩, nl⟩
end ProPGrothendieck.CurveTowers.W
