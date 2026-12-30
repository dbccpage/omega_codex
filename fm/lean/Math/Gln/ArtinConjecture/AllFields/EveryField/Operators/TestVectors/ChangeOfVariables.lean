import Gln.ArtinConjecture.AllFields.EveryField.Operators.TestVectors.CoefficientMaps
import Gln.ArtinConjecture.AllFields.EveryField.Operators.KernelFaces.KernelCochain
import Gln.ArtinConjecture.AllFields.EveryField.Operators.ZetaCoefficients.CoefficientFormula
import Gln.ArtinConjecture.AllFields.EveryField.Operators.ZetaCoefficients.WeakHypothesis
noncomputable section
open scoped Classical Pointwise
open Matrix Module Topology Function
namespace ArtinAllFields.EF.Op.TestVectors₂
open Ch ArtinAllFields.Cx Lc
open scoped ArtinAllFields.Cx.Tr
open Tr (off mem_off)
variable {p j N : ℕ} [Fact p.Prime] [Fact j.Prime] {k K A R V W M : Type} [Field k] [Field K] [NumberField K] [Algebra k K] [CommRing A] [CommRing R] [AddCommGroup V] [Module A V]
  [AddCommGroup W] [Module R W] [AddCommGroup M] (X : Side p K) {S : Set (Pl K)} {y : Mat K N N} {g : GA K N} {χ : Kˣ →* A}
  {c : List (MatrixSiteVertex k K N) → Set (Mat K N N) → A} {la : (Af K)ˣ → A}

theorem finrank_supp (lt : wild (p * j) K ⊂ S) {s : List (Kx N N K)} {T F} (inv : y ∈ invOn N S) (h : y ∈ supp p j T (s.map (filteredMapsVertex k))) (sh : Shares s F) :
    finrank K F.1 = finrank K F.2 := by
  have e : ∀ v ∈ s.map (filteredMapsVertex k), nilrad F ⊆ v.2 ∧ (v.2 : Set (SquareMatrix₁₃ N K)) ⊆ parab F := List.forall_mem_map.2 fun v m => KernelFaces.nilrad_subset_toMV_subset_parab (sh v m)
  have hj : Near (wild j K) (parab F.swap) _ := KernelFaces.near_mono h.2.1 fun ξ z x m => (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff ..).1 fun φ hφ => by_contra fun ne => by
    obtain ⟨f, rfl⟩ := (dotProductEquiv K (Fin N)).surjective φ
    have hf : ∀ w ∈ F.1, f ⬝ᵥ w = 0 := (Submodule.mem_dualAnnihilator _).1 hφ
    have := z (vecMulVec x ((f ⬝ᵥ ξ *ᵥ x)⁻¹ • f)) <| by
      simp only [Submodule.mem_iInf]
      refine fun v hv => (e v hv).1 ⟨fun w hw => ?_, fun w _ => ?_⟩ <;> rw [vecMulVec_mulVec, op_smul_eq_smul]
      exacts [by simp [hf w hw], F.2.smul_mem _ m]
    rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm, smul_dotProduct, smul_eq_mul, inv_mul_cancel₀ (by exact ne), ← (algebraMap ℚ K).map_one, Algebra.trace_algebraMap] at this
    simp [Module.finrank_pos.ne'] at this
  have d := KernelFaces.invOn_le lt inv
  obtain ⟨g, r⟩ := exists_rel (Lc.finite_wild j K) (KernelFaces.dom_wild d).2
  obtain ⟨v, m⟩ := EpsilonCharacter.wild_nonempty j K
  obtain ⟨w, n, z⟩ := d.2
  have a := KernelFaces.flip_le (g := Lc.evG v g⁻¹) (U := EndAndLeviPositions.bc _ F.2) (U' := EndAndLeviPositions.bc _ F.1) <| by
    have := KernelFaces.near_parab hj m; rwa [KernelFaces.rel_inv r, KernelFaces.ev_splice, if_pos m] at this
  have le : ⨆ v ∈ s.map (filteredMapsVertex k), v.2 ≤ KernelFaces.parabS k F := iSup₂_le fun v m => (e v m).2
  have b := KernelFaces.flip_le (g := .mkOfDetNeZero (y.map (ev w)) (by rwa [RingHom.map_det] at z)) (KernelFaces.near_parab (F := F) (KernelFaces.near_mono h.1 le) n)
  simp only [EndAndLeviPositions.finrank_baseChange₂] at a b
  exact le_antisymm b.1 a.1

theorem isKer_plain (lt : wild (p * j) K ⊂ S) {T} (h : (site p j k N χ T).IsCochain c) : IsKer S ∅ (fun s => c (s.map (filteredMapsVertex k))) (chi χ) where
  dist _ := (h.dist _ trivial).mono (KernelFaces.invOn_le lt)
  supp _ _ Y sh n t := h.supp _ Y trivial (t.mono (KernelFaces.invOn_le lt)) (Set.disjoint_left.2 fun _ m k => n (finrank_supp lt (t.3 m) k sh))
  sym γ r Y t := by
    rw [← h.sym _ ⟨γ, rfl⟩ _ Y trivial (t.mono (KernelFaces.invOn_le lt)), chi_apply, ← mul_assoc, symOf, ← map_mul]
    simp [comp_def, KernelFaces.toMV_movePairVertex_eq_act]

theorem rel_nat (le : X.P ⊆ S) (r : Tr.Rel S y g) : Tr.Rel S (natMat X y) (X.nat g) ∧ idem Sᶜ • natMat X y = idem Sᶜ • y := by
  rw [KernelFaces.nat_eq (rel_mono r le), KernelFaces.sp]
  refine ⟨?_, by simp [smul_smul, idem_mul, Set.inter_eq_left.2 (Set.compl_subset_compl.2 le), (disjoint_compl_left.mono_right le).inter_eq]⟩
  rw [Tr.Rel, smul_add, smul_comm _ _ y, r, smul_comm _ _ g.val, ← smul_add]; rfl

variable [Algebra ℤ_[p] A]

theorem integ_nat (nil : IsNilpotent (p : A)) {μ : _ → A} (d : Kron.IsDist (dom p j K N) μ) {f : _ → V} (s : IsSch (dom p j K N) f) (L : V →+ W) :
    L (integ (fun U => integ μ (KernelFaces.toKerIntegrand A X U)) f) = vectorValuedIntegral₂ μ fun y => L.comp ((smulAddHom A V).flip (((KernelFaces.dens A X y)⁻¹ ^ N : Aˣ).val • f (natMat X y))) := by
  have I := KernelFaces.isKer_nat (j := j) (N := N) X nil
  have t {w} (m : w ∈ s.finite.toFinset.erase 0) := s.fibre (Finset.ne_of_mem_erase m)
  have sc (w m) := (I.2 _ (@t w m)).comp (· • w) (zero_smul A w)
  have e (y) : ((KernelFaces.dens A X y)⁻¹ ^ N : Aˣ).val • f (natMat X y) = ∑ w ∈ s.finite.toFinset.erase 0, KernelFaces.toKerIntegrand A X (f ⁻¹' {w}) y • w := by
    rw [Finset.sum_congr rfl fun w m => by rw [KernelFaces.toKerIntegrand_eq X (t m).3], Finset.sum_erase _ (by simp)]
    simp
  simp only [e]
  rw [← map_integ_eq_vint d (.sum sc), integ_sum d sc, s.integ_eq (by unfold KernelFaces.toKerIntegrand; simpa using integ_zero d.empty), ← Finset.sum_erase (a := 0) s.finite.toFinset (by simp)]
  exact congrArg L (Finset.sum_congr rfl fun w m => (integ_map d (I.2 _ (t m)) (LinearMap.toSpanSingleton A V w)).symm)

theorem wt_nat (le : X.P ⊆ S) (r : Tr.Rel S y g) (a o) : ((KernelFaces.dens A X y)⁻¹ ^ N : Aˣ) * Tr.wt X S stdTest la a (natMat X y) (mix S (X.nat g * a, o)) =
    st S o y a • la (X.cls a / X.cls (mix S (X.nat g * a, o))) := by
  rw [← st_congr (b' := mix S (X.nat g * a, o)) (a' := a) Tr.part_mix' rfl]
  have e : part X.P (mix S (X.nat g * a, o)) = part X.P (X.nat g * a) := by
    simpa only [part_part, Set.inter_eq_left.2 le] using congrArg (part X.P) (Tr.part_mix (S := S) (a := X.nat g * a) (b := o))
  generalize mix S (X.nat g * a, o) = x at e
  replace e : eps p X.P A (X.cls x) = eps p X.P A (X.cls (X.nat g * a)) := by simp only [eps, MonoidHom.comp_apply, ← cls_part, e]
  have o : X.orientationGenerator A a x = (KernelFaces.dens A X y ^ N : Aˣ) := by
    rw [KernelFaces.dens_eq X (rel_mono r le), Side.orientationGenerator, ← div_pow, map_pow, map_div, e, map_mul, map_mul, mul_div_cancel_right, Side.cls, MonoidHom.comp_apply, X.nat_nat]
  have s (b y : Mat K N N) : idem Sᶜ • (b * y * a.val) = b * (idem Sᶜ • y) * a.val := by simp
  rw [Tr.wt, o, mul_right_comm, mul_comm, inv_pow, Units.mul_inv_cancel_right, st, s, s, (rel_nat X le r).2]
  unfold stdTest; split_ifs <;> simp

theorem zetaKernel_natMat_eq_testCorrespondence (h : IsZData p S χ (cong p K N) (cong p K N) stdTest la) (r : Tr.Rel S y g) {π : Submodule R (GA K N → W)} {f} (m : f ∈ coef S (cong p K N) π)
    (ℓ : A →+ R) (a) (b : A) : contract ℓ (b • ((KernelFaces.dens A X y)⁻¹ ^ N : Aˣ).val • X.zetaKernel S (cong p K N) stdTest la (fun a => (1 : A) ⊗ₜ[ℤ] f a) (a, natMat X y)) =
      corr X S ∅ (coeffTest la ℓ .id · f) (a, y) b := by
  have le : X.P ⊆ S := X.nonempty.2.1.trans h.lev.wild
  obtain ⟨ι, _, o, ro⟩ := Tr.exists_reps h.lv₂ m
  obtain ⟨Q, hQ⟩ : ∃ Q : Finset (GA K N ⧸ off S (cong p K N)), ∀ x, f x ≠ 0 → QuotientGroup.mk x ∈ Q := ⟨Finset.univ.image fun i => QuotientGroup.mk (o i),
    fun x n => let ⟨i, k⟩ := ro.2 x n; Finset.mem_image.2 ⟨i, by simp, QuotientGroup.eq.2 k⟩⟩
  have rQ : Tr.Reps S (cong p K N) (fun q : Q => q.1.out) f :=
    ⟨fun i j e => Subtype.ext (by simpa using QuotientGroup.eq.2 e), fun x n => ⟨⟨_, hQ x n⟩, QuotientGroup.eq.1 (QuotientGroup.out_eq' _)⟩⟩
  have c : IsCarriedByLattices Q (coeffTest la ℓ .id · f) := fun q n x b => by
    have e : QuotientGroup.mk (mix S (b, q.out)) = q := .trans (QuotientGroup.eq.2 (by simp [mem_off])) q.out_eq'
    have : f (mix S (b, q.out)) = 0 := by_contra fun k => n (e ▸ hQ _ k)
    ext; simp [this]
  rw [Tr.zetaKernel_eq_sum X h (ZetaCoefficients.coef_top A m ((1 : A) ⊗ₜ[ℤ] ·) (by simp)) (rQ.mono (by simp +contextual)) (rel_nat X le r).1, c.corr X, if_pos ⟨r.invOn, by simp [gOf]⟩,
    Finset.smul_sum, Finset.smul_sum, map_sum, AddMonoidHom.finset_sum_apply]
  rw [← Q.sum_coe_sort]
  refine Finset.sum_congr rfl fun q _ => ?_
  have : mix S (X.nat (gOf (S \ ∅) y) * a, q.1.out) = mix S (X.nat g * a, q.1.out) := by
    rw [gOf_eq r Set.diff_subset, Tr.eq_iff S]; simp [X.nat_part, part_part]
  simp only [term_eq, this, TensorProduct.smul_tmul', smul_eq_mul, mul_one, wt_nat X le r, ZetaCoefficients.contract_tmul, mul_smul_comm, map_zsmul, smul_assoc]
  rw [mul_comm b]; rfl

theorem coeff_eq_op [NeZero N] (nil : IsNilpotent (p : A)) (lev : IsLev p S) (lt : wild (p * j) K ⊂ S) (hc : (site p j k N χ (wild p K)).IsCocycle (dimX K N) c)
    (tw : IsTwFn S χ la) (ℓ : A →+ R) (π : Submodule R (GA K N → W)) (𝒜) :
    coeff X S (toKer X c) la ℓ (X.sys (coef S (cong p K N) π) 𝒜) = op X S ∅ (cong p K N) (fun s => c (s.map (filteredMapsVertex k))) (coeffTest la ℓ .id) _ _ := by
  have h := IsZeta.toZ' ⟨lev, nil, KernelFaces.toKer_cocycle X nil lt hc, tw⟩
  have le : X.P ⊆ S := X.nonempty.2.1.trans lev.wild
  have dc {η η' : _ → _ → (X.sys (coef S (cong p K N) π) 𝒜).Ch} (e : ∀ s, ∀ f ∈ (X.sys (coef S (cong p K N) π) 𝒜).sub s, η s f = η' s f) :
      (X.sys (coef S (cong p K N) π) 𝒜).desc η = Sys.desc _ η' := by simp +contextual only [Sys.desc, e]
  refine dc fun s f m => ?_
  have P := (h.isTransfer (A := ∅) (π := (⊤ : Submodule A (GA K N → TensorProduct ℤ A W))) fun _ => False.elim).isPull
  conv_lhs => rw [← List.map_id s]
  refine Fib.pull_eq_of_coef id fun u hu t r o => ?_
  have sc := (Tr.mem_testsOn_iff_isSch.1 (Ch.Pl.coef_sub P (X.isFund N N).1 (s := s) (ZetaCoefficients.coef_top A m ((1 : A) ⊗ₜ[ℤ] ·) (by simp)) hu o).1).1
  simp only [Prod.map_id, List.map_id]
  refine congrArg (Sys.of _ _) (funext fun a => (integ_nat X nil (hc.dist _ trivial) ((sc.comp (· a) rfl).mono (KernelFaces.invOn_le lt)) (contract ℓ)).trans (congrArg _ ?_))
  ext y b
  simp only [Ch.Pl.coef, AddMonoidHom.comp_apply, AddMonoidHom.flip_apply, smulAddHom_apply, AddMonoidHom.smul_apply]
  obtain n | i := em' (y ∈ invOn N S)
  · rw [corr_eq_zero_of_not_mem_invOn X (z := (a, y)) n, Tr.zker_eq_zero_of_not_rel X fun ⟨_, r⟩ => n ((KernelFaces.isInv_nat X (Tr.isOpen_invOn lev.finite) (fun _ h v m => h v (le m))
      fun _ _ e => forall₂_congr fun v _ => (e v).not).mem.1 r.invOn)]
    simp
  obtain ⟨g, r⟩ := exists_rel lev.finite i
  have (j : SubspaceFlagVertex K N) : X.zetaLattice S (cong p K N) j (a, natMat X y) = lat X (S \ ∅) (cong p K N) j (a, y) := by
    rw [(rel_nat X le r).1.zetaLattice_eq_smul, lat, Set.diff_empty, gOf_eq r subset_rfl]
    congr 1; rw [Tr.eq_iff S]; simp [X.nat_part, part_part]
  simp only [this]
  generalize X.fund N N _ t = n
  rw [← zetaKernel_natMat_eq_testCorrespondence X h.1 r m, ← map_zsmul, smul_comm n, smul_comm n]

end ArtinAllFields.EF.Op.TestVectors₂
