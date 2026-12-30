import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.ZetaCorrespondence.ChainPullback
import Gln.ArtinConjecture.AllFields.EveryField.Operators.ZetaCoefficients.AlgebraLift
noncomputable section
open scoped Classical
open Matrix Filter Topology Function
namespace ArtinAllFields.EF.Op.EulerCycleRatio.ZetaCorrespondence₂
open Ch ArtinAllFields.Cx ArtinAllFields.Cx.Lc
open _root_.ArtinAllFields.Kron (IsTest IsDist)
open ArtinSoluble.Z.K.Ad (val integralFiniteAdeles₈)
variable {p N : ℕ} [Fact p.Prime] {k K O M W : Type} [Field k] [Field K] [NumberField K] [Algebra k K] [CommRing O] [AddCommGroup M] [AddCommGroup W]
  [Module O M] [Module O W] (X : Side p K) {S : Set (Pl K)} {𝒜 : Set (Mat K N N → O)} {𝒮 : Submodule O (GA K N → W)} {f : GA K N → W} {g : GA K N} {y : Mat K N N}
  {R A W' : Type} [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup W'] [Module R W'] (φ : O →+* R) {χ : Kˣ →* A} {la : (Af K)ˣ → A} {j : ℕ} [Fact j.Prime]
  {c : List (MatrixSiteVertex k K N) → Set (Mat K N N) → A}
open Tr (carry)
open scoped TensorProduct

variable (S la c) in
def ofKer (D : IdealsPrimeTo S) (r : List (MatrixSiteVertex k K N)) (h : Mat K N N → O) : A := integ (c r) fun y => φ (h y) • la (cl S D.rep y)

theorem twFn_cl_dv_rep_eq (tw : IsTwFn S χ la) (x) : la (cl S (dv S x).rep y) = la (cl S x y) := by
  obtain ⟨u, h, e⟩ := exists_unit (divisor_rep (dv S x))
  rw [e, cl_mul, tw.unram _ u h]

theorem isSch_smul_twFn_cl (fin : S.Finite) (tw : IsTwFn S χ la) {h : Mat K N N → O} (s : IsSch (invOn N S) (φ ∘ h)) (x) : IsSch (invOn N S) fun y => φ (h y) • la (cl S x y) := by
  simpa only [Algebra.smul_def, mul_comm, Function.comp] using KernelFaces.isSch_mul (s.comp _ (algebraMap R A).map_zero) (smooth_cl fin tw.smooth x)

theorem isModuleValuedCorrespondence_ofKer [Module O A] (sm : ∀ (o : O) (a : A), o • a = φ o • a) (fin : S.Finite) (lt : wild (p * j) K ⊂ S) (tw : IsTwFn S χ la)
    (sch : ∀ h ∈ locs S 𝒜, IsSch (invOn N S) (φ ∘ h)) {T} (hc : (site p j k N χ T).IsCochain c) : IsModuleValuedCorrespondence 𝒜 (ofKer S φ la c) := by
  have s {h} (m : h ∈ locs S 𝒜) x := (isSch_smul_twFn_cl φ fin tw (sch h m) x).mono (KernelFaces.invOn_le lt)
  refine ⟨fun D r => ⟨fun h m h' m' => ?_, fun o h m => ?_⟩, fun D r dead h m => integ_eq_zero (s m _) fun U t _ =>
    hc.supp r U trivial t ((dead.disjoint Fact.out).mono_left t.3), fun D γ r h m => ?_⟩
  · simp only [ofKer, Pi.add_apply, map_add, add_smul]; exact integ_add (hc.dist r trivial) (s m _) (s m' _)
  · simp only [ofKer, Pi.smul_apply, smul_eq_mul, map_mul, mul_smul, sm, ← algebraMap_smul A (φ o)]; exact integ_smul (hc.dist r trivial) (s m _) _
  let e := mulHomeo (part (.univ : Set (Pl K)) (rat γ.2)) (part (.univ : Set (Pl K)) (rat γ.1⁻¹))
  have s' : IsSch (dom p j K N) _ := ((s m (D * dvPrincDetRatio S γ).rep).precomp e.isClosedEmbedding).mono fun _ => (KernelFaces.move_dom (T := .univ) (γ := γ)).1
  refine ((Group.isUnit (γ.1.det / γ.2.det)).map χ).mul_left_cancel ?_
  rw [ofKer, ← integ_image e.surjective, ← smul_eq_mul, ← integ_mul_left (by simpa using (hc.dist _ trivial).empty) s']
  refine (integ_congr s' fun U t _ => hc.sym _ ⟨γ, rfl⟩ r U trivial t).trans ?_
  have k y : φ (h (e y)) • la (cl S (D * dvPrincDetRatio S γ).rep (e y)) = χ (γ.1.det / γ.2.det) • φ (h (e y)) • la (cl S D.rep y) := by
    by_cases z : h (e y) = 0
    · simp [z]
    rw [show D * dvPrincDetRatio S γ = dv S (D.rep * princ (γ.1.det / γ.2.det)) by rw [map_mul, divisor_rep]; rfl, twFn_cl_dv_rep_eq tw, smul_comm, smul_eq_mul, ← tw.princ,
      ← cl_move fin ((KernelFaces.move_invOn (T := .univ) (γ := γ)).1 (invOn_of_ne m z))]; rfl
  simp only [k]
  exact integ_smul (hc.dist r trivial) ((isSch_smul_twFn_cl φ fin tw (h := h ∘ e)
    (((sch h m).precomp e.isClosedEmbedding).mono fun _ => (KernelFaces.move_invOn (T := .univ) (γ := γ)).1) _).mono (KernelFaces.invOn_le lt)) _

theorem lattice_finite_support_fund_zlat [NeZero N] (r : Tr.Rel S y g) (s : List (SubspaceFlagVertex K N)) (t) :
    (support fun q : GA K N ⧸ Tr.off S (cong p K N) => X.fund N N (s.map (X.zetaLattice S (cong p K N) · (q.out, y))) t).Finite := by
  have F := (X.isFund N N).1
  rcases eq_or_ne s [] with rfl | ne
  · simp [F.nil]
  obtain ⟨T, hT⟩ := Tr.exists_finset_zetaLattice_orbits X S isLv_congruence_group ne
  choose! T' hT' using fun l h => (F.per l h).fin
  have one l t₀ : {q : GA K N ⧸ Tr.off S (cong p K N) | t ≠ [] ∧ ∃ γ, (s.map (X.zetaLattice S (cong p K N) · (q.out, y))).map (X.latAct γ) = l ∧ t.map (γ • ·) = t₀}.Subsingleton := by
    rintro q ⟨n, γ, a, b⟩ q' ⟨-, δ, rfl, rfl⟩
    obtain ⟨v, m⟩ := List.exists_mem_of_ne_nil t n
    obtain rfl : γ = δ := mul_right_cancel (b := v.g) (congrArg Vx.g (List.map_inj_left.1 b v m))
    exact ((out_mem _).1 ((r.map_zetaLattice_eq_iff X r isLv_congruence_group ne _ _).1 ((X.latAct γ).injective.list_map a)).2).trans q'.out_eq
  refine (T.finite_toSet.biUnion fun l _ => (T' l).finite_toSet.biUnion fun t₀ _ => (one l t₀).finite).subset fun q n => ?_
  obtain ⟨γ, m⟩ := hT q.out y g r
  have good : ∀ x ∈ s.map fun j => X.latAct γ (X.zetaLattice S (cong p K N) j (q.out, y)), x ∈ X.good :=
    List.forall_mem_map.2 fun j _ => F.good_act _ _ (r.zetaLattice_eq_smul X j _ ▸ X.coset_good isOpen_cong le_rfl _)
  rw [mem_support, ← F.eqv γ, List.map_map] at n
  obtain ⟨δ, st, m'⟩ := hT' _ good _ n
  refine Set.mem_biUnion m (Set.mem_biUnion m' ⟨?_, δ * γ, ?_, ?_⟩)
  · rintro rfl; simpa [ne] using ((F.per _ good).supp _ n).1.symm
  · rw [List.map_map, map_mul]; exact List.map_congr_left fun j m => st ⟨_, List.mem_map.2 ⟨j, m, rfl⟩⟩
  · rw [List.map_map]; exact List.map_congr_left fun _ _ => mul_smul ..

variable (A) in
def graph (𝒮' : Submodule R (GA K N → W')) (L : (GA K N → W') → R) : Submodule A ((GA K N → A ⊗[ℤ] W') × A) :=
  .span A ((fun g => (fun a => 1 ⊗ₜ g a, algebraMap R A (L g))) '' 𝒮')

theorem of_graph {𝒮' : Submodule R (GA K N → W')} {L} (lin : LinOn 𝒮' L) (ℓ : A →ₗ[R] R) {z} (m : z ∈ graph A 𝒮' L) : L (contract ℓ.toAddMonoidHom ∘ z.1) = ℓ z.2 := by
  suffices ∀ b : A, ∃ g : 𝒮', (∀ a, contract ℓ.toAddMonoidHom (b • z.1 a) = g.1 a) ∧ lin.lm g = ℓ (b * z.2) by
    obtain ⟨g, a, b⟩ := this 1
    simp only [one_smul, one_mul] at a b
    exact (congrArg L (funext a)).trans b
  intro b
  induction m using Submodule.span_induction generalizing b with
  | zero => exact ⟨0, by simp, by simp⟩
  | add _ _ _ _ h k => exact (h b).elim fun g h => (k b).elim fun g' k => ⟨g + g', by simp [h, k], by simp [h, k, mul_add]⟩
  | smul c _ _ h => simpa only [mul_smul, mul_assoc, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul] using h (b * c)
  | mem _ h =>
    obtain ⟨g, m, rfl⟩ := h
    exact ⟨ℓ b • ⟨g, m⟩, by simp [TensorProduct.smul_tmul'], by rw [mul_comm, ← Algebra.smul_def, map_smul, map_smul]; exact mul_comm ..⟩

theorem integ_graph {Y : Type} [TopologicalSpace Y] {U : Set Y} {ν : Set Y → A} (d : IsDist U ν) {𝒮' : Submodule R (GA K N → W')} {L} (lin : LinOn 𝒮' L) (ℓ : A →ₗ[R] R)
    {z : Y → (GA K N → A ⊗[ℤ] W') × A} (s : IsSch U z) (m : ∀ y, z y ∈ graph A 𝒮' L) :
    L (contract ℓ.toAddMonoidHom ∘ fun a => integ ν fun y => (z y).1 a) = ℓ (integ ν fun y => (z y).2) := by
  have e a := integ_map d s (LinearMap.proj a ∘ₗ .fst A (GA K N → A ⊗[ℤ] W') A)
  have e' := integ_map d s (.snd A (GA K N → A ⊗[ℤ] W') A)
  simp only [LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.fst_apply, LinearMap.snd_apply] at e e'
  simp only [e, e']
  exact of_graph lin ℓ (integ_mem d.empty s m)

variable [Algebra ℤ_[p] A] {μ : (GA K N → W) → relativeCocycles₂ N K O} (h : IsCoefs p S 𝒮) (lev : IsLev p S) (hμ : IsMu X S 𝒜 𝒮 μ) (u : W →ₛₗ[φ] W') (m : f ∈ 𝒮)
include h lev hμ m

theorem lattice_mem (tw : IsTwFn S χ la) {𝒮' : Submodule R (GA K N → W')} {L t} (hL : ∀ g ∈ 𝒮, u ∘ g ∈ 𝒮' ∧ L (u ∘ g) = φ ((μ g).1 t)) (r : Tr.Rel S y g)
    (q : GA K N ⧸ Tr.off S (cong p K N)) :
    (fun a : GA K N => if q = a then X.zetaKernel S (cong p K N) stdTest la (fun a => (1 : A) ⊗ₜ[ℤ] u (f a)) (a, natMat X y) else 0,
      (KernelFaces.dens A X y ^ N).val * ∑ᶠ D, φ ((kf X S μ (dv S 1) f ((q, D), y)).1 t) • la (cl S D.rep y)) ∈ graph A 𝒮' L := by
  obtain ⟨Y, c, su⟩ := h.compact f m
  obtain ⟨T, e⟩ := exists_finset X S c
  have hL (o : GA K N) := hL _ (h.carry f m (pt X S q.out y * o) q.out)
  refine (congrArg (· ∈ graph A 𝒮' L) (Prod.ext (funext fun a => ?_) ?_)).mpr (Submodule.smul_mem _ (KernelFaces.dens A X y ^ N).val
    ((graph A 𝒮' L).sum_smul_mem (t := {o ∈ T | CarriesLatticeInto S q.out y o}) (fun o => la (cl S (GeneralLinearGroup.det q.out / o.det) y)) fun o _ => Submodule.subset_span ⟨_, (hL o).1, rfl⟩))
  · simp only [Prod.smul_fst, Prod.fst_sum, Pi.smul_apply, Finset.sum_apply, Function.comp, carry, ← out_mem]
    obtain ⟨w, rfl⟩ := mul_left_surjective q.out a
    simp only [inv_mul_cancel_left]
    split_ifs with hw
    swap; · simp
    have k x : la (cl S (x * w.det) y) = la (cl S x y) := by rw [cl_mul, tw.unram _ _ (dv_eq_one_iff_isSUnit.1 (dv_det_eq_one_of_mem_off hw))]
    rw [zetaKernel_natMat X lev tw.unram (fun v hv x => by rw [h.inv f m v hv]) r, zetaSum_mul X hw, e _ fun _ x n => ?_]
    · simp only [k]; rfl
    · rw [su _ (by rwa [map_mul, part_part, Set.compl_inter_self, part_empty, mul_one]), map_zero, TensorProduct.tmul_zero, smul_zero]
  have e (z : LatticeIdealPair p N S × Mat K N N) : kf X S μ (dv S 1) f z = _ := e _ (fun _ _ n => by rw [carry_zero su n, hμ.lin.zero, smul_zero]) _ _
  simp only [e]
  simp only [Prod.smul_snd, Prod.snd_sum, smul_eq_mul, hL, Submodule.coe_sum, Finset.sum_apply, map_sum, Finset.sum_smul, map_one, mul_one]
  rw [finsum_sum_comm]
  swap; · exact fun o _ => (Set.finite_singleton (dv S (GeneralLinearGroup.det q.out / o.det))).subset (support_subset_iff'.2 fun D n => by rw [if_neg (Ne.symm n)]; simp)
  refine congrArg _ (Finset.sum_congr rfl fun o _ => ?_)
  rw [finsum_eq_single _ (dv S (GeneralLinearGroup.det q.out / o.det)) fun D n => by rw [if_neg n.symm]; simp, if_pos rfl, one_smul, twFn_cl_dv_rep_eq tw, Algebra.smul_def, mul_comm]

variable [NeZero N] (st : Stable 𝒜) (lt : wild (p * j) K ⊂ S) (sch : ∀ h ∈ locs S 𝒜, IsSch (invOn N S) (φ ∘ h))
include st lt sch

set_option maxHeartbeats 600000 in
theorem coeffCo_eq [Module O A] (hb : IsModuleValuedCorrespondence 𝒜 (ofKer S φ la c)) (dist : ∀ r, IsDist (dom p j K N) (c r)) (Z : IsZeta X S χ (toKer X c) la) (ℓ : A →ₗ[R] R)
    {π : Submodule R (GA K N → W')} {L : _ → _ → R} (lin : ∀ t, LinOn (coef S (cong p K N) π) (L t))
    (hL : ∀ t, ∀ g ∈ 𝒮, u ∘ g ∈ coef S (cong p K N) π ∧ L t (u ∘ g) = φ ((μ g).1 t)) (s) :
    ZetaCoefficients.coeffCo X S (cong p K N) (cong p K N) stdTest (toKer X c) la ℓ.toAddMonoidHom L s (u ∘ f) = ℓ (value X S 𝒮 μ (ofKer S φ la c) (Sys.of _ s f)) := by
  have P := isPull X h lev hμ st 1 (by simp)
  have F := (X.isFund N N).1
  rw [value_of X h lev hμ st hb m, P.map_pull (s := s) F m ℓ fun r => ((hb.isCo X _).lin r).zero]
  conv_lhs => rw [← List.map_id s]
  refine Fib.pull_eq_of_coef id fun v hv t r o => ?_
  have sG := (Tr.mem_testsOn_iff_isSch.1 (Ch.Pl.coef_sub (Z.toZ'.isPull (.sys ⊤ .univ fun _ _ _ _ => trivial)) F
    (ZetaCoefficients.coef_top A (hL [] f m).1 (fun w => (1 : A) ⊗ₜ[ℤ] w) (by simp)) hv o).1.1).1
  have mH : _ ∈ fns p S 𝒜 := (Ch.Pl.coef_sub P F m hv o).1
  simp only [Prod.map_id, List.map_id, cup, co]
  generalize (r.take _).map forget = t₁
  generalize r.drop _ = r₂
  set H := Ch.Pl.coef (X.fund N N) (lat X S) (kf X S μ (dv S 1) f) v t
  set G := Ch.Pl.coef (X.fund N N) (X.zetaLattice S (cong p K N)) (X.zetaKernel S (cong p K N) stdTest la fun a => (1 : A) ⊗ₜ[ℤ] (u ∘ f) a) v t
  have sq (q : LatticeIdealPair p N S) := isSch_smul_twFn_cl φ lev.1 Z.cls (sch _ (mH.2.1 q t₁)) q.2.rep
  have sσ := IsSch.sum (s := mH.1.toFinset) fun q _ => sq q
  rw [finsum_eq_sum_of_support_subset_of_finite _ (hb.supp H _ _) mH.1]
  simp only [ofKer]
  rw [← integ_sum (dist _) fun q _ => (sq q).mono (KernelFaces.invOn_le lt)]
  have pw y (hy : y ∈ invOn N S) : (fun a => G (a, natMat X y), (KernelFaces.dens A X y ^ N).val * ∑ q ∈ mH.1.toFinset, φ ((H (q, y)).1 t₁) • la (cl S q.2.rep y)) ∈
      graph A (coef S (cong p K N) π) (L t₁) := by
    obtain ⟨g, r⟩ := exists_rel lev.1 hy
    have fin := lattice_finite_support_fund_zlat X (rel_nat X lev r).1 v t
    set n := fun q : GA K N ⧸ Tr.off S (cong p K N) => X.fund N N (v.map (X.zetaLattice S (cong p K N) · (q.out, natMat X y))) t
    refine (congrArg (· ∈ graph A _ _) (Prod.ext (funext fun a => ?_) ?_)).mpr
      (Submodule.sum_mem _ (t := fin.toFinset) fun q _ => zsmul_mem (lattice_mem X φ h lev hμ u m Z.cls (hL t₁) r q) (n q))
    · have : G (a, natMat X y) = n a • X.zetaKernel S (cong p K N) stdTest la (fun a => (1 : A) ⊗ₜ[ℤ] u (f a)) (a, natMat X y) :=
        congrArg (fun l => X.fund N N (v.map l) t • _) (funext fun j => (lat_mk X lev r j 1).symm)
      simp only [Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply, smul_ite, smul_zero, Finset.sum_ite_eq', this]
      exact (ite_eq_left_iff.2 fun z => by rw [not_not.1 (mt fin.mem_toFinset.2 z), zero_smul]).symm
    have su : (support fun q : LatticeIdealPair p N S => φ ((H (q, y)).1 t₁) • la (cl S q.2.rep y)) ⊆ support (curry H) := fun q n e =>
      n (by simp [show H (q, y) = 0 from congrFun e y])
    simp only [Prod.snd_sum, Prod.smul_snd, ← mul_smul_comm, ← Finset.mul_sum]
    rw [← finsum_eq_sum_of_support_subset_of_finite _ su mH.1, finsum_curry _ (mH.1.subset su), ← finsum_eq_sum_of_support_subset_of_finite _ ?_ fin]
    swap; · exact fun _ => left_ne_zero_of_smul
    refine congrArg _ (finsum_congr fun q => .trans (finsum_congr fun D => ?_) (smul_finsum' _ ?_).symm)
    · rw [← smul_assoc, ← map_zsmul]; rfl
    refine ((kf_cut X h lev hμ m (u := 1) (by simp) (List.cons_ne_nil default []) [lat X S default ((q, 1), y)]).1.image Prod.snd).subset fun D n => ⟨(q, D), fun e => n ?_, rfl⟩
    have : kf X S μ (dv S 1) f ((q, D), y) = 0 := Set.indicator_apply_eq_zero.1 (congrFun e y) rfl
    simp only [this, Submodule.coe_zero, Pi.zero_apply, map_zero, zero_smul]
  obtain ⟨σ, hσ⟩ : ∃ σ : _ → A, ∀ y, ∑ q ∈ mH.1.toFinset, φ ((H (q, y)).1 t₁) • la (cl S q.2.rep y) = σ y := ⟨_, fun _ => rfl⟩
  simp only [hσ] at pw sσ ⊢
  have inv := KernelFaces.isInv_nat X (Tr.isOpen_invOn (N := N) lev.1) (fun _ h v m => h v (P_le X lev m)) fun _ _ e => forall₂_congr fun v _ => (e v).not
  have s₂ := inv.isSchwartz_comp (KernelFaces.isSch_mul sσ (d := fun y => (KernelFaces.dens A X y ^ N).val) fun y hy => (KernelFaces.dens_smooth X Z.nil fun v m => hy v (P_le X lev m)).mono fun _ e => by rw [e])
  have dK : IsDist (invOn N S) (toKer X c (r₂.map pairUp)) := Z.ker.dist _ trivial
  have key := integ_graph dK (lin t₁) ℓ (sG.pair s₂) (fun y => by
    by_cases hy : y ∈ invOn N S
    · simpa only [inv.inv hy] using pw _ (inv.mem.2 hy)
    · exact (congrArg (· ∈ graph A _ _) (support_subset_iff'.1 (sG.pair s₂).sub y hy)).mpr (zero_mem _))
  dsimp only at key
  refine key.trans <| congrArg ℓ ((KernelFaces.integ_nat X Z.nil (dist _) (s₂.mono (KernelFaces.invOn_le lt))).trans ?_)
  rw [List.map_map]
  refine congrArg _ (funext fun y => ?_)
  by_cases hy : y ∈ invOn N S
  · rw [inv.inv hy, inv_pow, Units.inv_mul_cancel_left]
  · simp only [support_subset_iff'.1 sσ.sub _ hy, support_subset_iff'.1 sσ.sub _ (mt inv.mem.1 (mt inv.mem.1 hy)), mul_zero]

end ArtinAllFields.EF.Op.EulerCycleRatio.ZetaCorrespondence₂
