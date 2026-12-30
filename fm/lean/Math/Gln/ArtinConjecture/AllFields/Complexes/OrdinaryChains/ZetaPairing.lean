import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Zeta
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.ZetaCorrespondence
import Gln.ArtinConjecture.AllFields.Chains.ScalarSystem
noncomputable section
open scoped Classical Pointwise
open Matrix Function Topology Filter
namespace ArtinAllFields.Cx.ZetaPairing
open Ch Lc Tr
variable {p N : ℕ} [Fact p.Prime] {K R W Y Q : Type} [Field K] [NumberField K] [CommRing R] [AddCommGroup W] [Module R W] (X : Side p K) (S : Set (Pl K))

variable (N) in
def scal : Scal (GeneralLinearOver K N) (GA K N) (X.latAct (N := N)) X.good where
  emb := X.emb
  rt := (part S).comp X.emb
  U := cong p K N
  V := (cong p K N).map (part Sᶜ)
  lat x := x • (cong p K N : Set (GA K N))
  isOpen := isOpen_cong
  isCompact := isCompact_cong
  le := by rintro _ ⟨u, m, rfl⟩; exact part_mem_cong _ m
  comm := by rintro γ _ ⟨u, -, rfl⟩; exact part_commute _ _ disjoint_compl_left _ _
  lat_eq _ _ := leftCoset_eq_iff _
  lat_mul _ _ := mul_smul ..
  lat_good := X.coset_good isOpen_cong le_rfl
  cocompact := (X.finite_classes (isOpen_cong (p := p) (N := N))).elim fun T k => ⟨_, T.finite_toSet.isCompact.mul (isCompact_cong (p := p)),
    fun x => (k x).imp fun _ ⟨u, m, t⟩ => ⟨_, t, u⁻¹, inv_mem m, mul_inv_cancel_right _ _⟩⟩

def pt (z : Pt N N K) : GA K N := mix S ((Classical.epsilon (Tr.Rel S z.2))⁻¹, z.1)

variable (R) in
def mulAt (e : Q → Y) : (Q → W) →ₗ[R] (Y → R) →ₗ[R] Q → W := .mk₂ R (fun k ψ z => ψ (e z) • k z) (fun _ _ _ => funext fun _ => smul_add ..)
  (fun _ _ _ => funext fun _ => smul_comm ..) (fun _ _ _ => funext fun _ => add_smul ..) fun _ _ _ => funext fun _ => mul_smul ..

theorem mulAt_apply (e : Q → Y) (k : Q → W) (ψ z) : mulAt R e k ψ z = ψ (e z) • k z := rfl

variable {S} {z : Pt N N K} {g : GA K N} {T : Set (Pl K)} {π : Submodule R (GA K N → W)} {f : GA K N → W} {A : Set (Pos K)} {U : Subgroup (GA K N)}

theorem pt_eq (h : Tr.Rel S z.2 g) : pt S z = mix S (g⁻¹, z.1) := by
  have e := part_eq_iff.2 (Eq.trans (Eq.symm (Classical.epsilon_spec (p := Tr.Rel S z.2) ⟨g, h⟩)) h)
  rw [pt, mix_eq, mix_eq, map_inv, map_inv, e]

theorem zetaLattice_cong_eq (h : Tr.Rel S z.2 g) (j) : X.zetaLattice S (cong p K N) j z = (scal N X S).ℓ j.g (pt S z) :=
  (h.zetaLattice_eq_smul X j z.1).trans (congrArg (· • (cong p K N : Set (GA K N))) (ga_ext fun v => by by_cases m : v ∈ S <;> simp [pt_eq h, scal, m, -evalGL_emb]))

theorem pt_mv {γ} (h : Tr.Rel S (X.mv γ⁻¹ z).2 g) : pt S (X.mv γ⁻¹ z) = (X.emb γ.1)⁻¹ * pt S z * part S (X.emb γ.2) := by
  have k := h.mv X γ
  rw [Side.mv, ← mvMat_mul, mul_inv_cancel, mvMat_one] at k
  rw [pt_eq h, pt_eq k]; exact ga_ext fun v => by by_cases m : v ∈ S <;> simp [Side.mv, m, -evalGL_emb]

theorem framed : Scal.Framed (X.sys (coef T U π) A) .univ Vx.g := ⟨X.valid_sys, fun _ _ _ => ⟨trivial, rfl⟩, by simp⟩

theorem exists_level {ψ} (h : ψ ∈ (scal N X S).fns R) : ∃ U, IsLevelSubgroup p U ∧ (∀ u ∈ cong p K N, part Sᶜ u ∈ U) ∧ ∀ u ∈ U, ∀ x, ψ (x * u) = ψ x := by
  obtain ⟨q, q0, k⟩ := hasBasis_cong.eventually_iff.1 (h.2.1.isCompact.eventually_forall_of_forall_eventually (x₀ := 1) (P := fun u x => ψ (x * u) = ψ x)
    fun x _ => (((h.1.comp_continuous (continuous_snd.mul continuous_fst)).prodMk (h.1.comp_continuous continuous_snd)) {r | r.1 = r.2}).mem_nhds (by simp))
  have : NeZero q := ⟨q0⟩
  refine ⟨cong p K N ⊓ (cong q K N).comap (part S), ⟨isOpen_cong.inter (isOpen_cong.preimage (continuous_part S)), inf_le_left,
    fun T u m => ⟨part_mem_cong _ m.1, by simpa [part_part, Set.inter_comm] using part_mem_cong T (Subgroup.mem_comap.1 m.2)⟩⟩,
    fun u m => ⟨part_mem_cong _ m, by simp [part_part]⟩, fun u m x => ?_⟩
  rw [← part_mul_compl S u, ← mul_assoc, h.2.2 _ ⟨u, m.1, rfl⟩]
  by_cases a : ψ x = 0; swap; exact k m.2 x (subset_closure a)
  by_cases b : ψ (x * part S u) = 0; rw [a, b]
  simpa using (k (inv_mem (Subgroup.mem_comap.1 m.2)) _ (subset_closure b)).symm

variable (S z f) in
def KernelTermsIn (E : Finset (GA K N ⧸ U.map (part Sᶜ))) : Prop := ∀ x ∉ E, idem S • x.out.val = idem S • (z.2 * z.1.val) → f x.out = 0

variable [Algebra ℤ_[p] R]

theorem eventually_atTop_car_of_mem_coef (lv : IsLevelSubgroup p U) (le : T ⊆ S) (fin : S.Finite) (m : f ∈ coef T U π) (z) : ∀ᶠ E in atTop, KernelTermsIn (U := U) S z f E := by
  obtain ⟨π', e⟩ := exists_coef (π := π) le fin lv
  obtain ⟨ι, _, o, r⟩ := exists_reps lv (e.le m)
  have k (i) : {x : GA K N ⧸ U.map (part Sᶜ) | idem S • x.out.val = idem S • (z.2 * z.1.val) ∧ (o i)⁻¹ * x.out ∈ off S U}.Subsingleton := fun x a y b => by
    have m : x.out⁻¹ * y.out ∈ off S U := by simpa [mul_assoc] using mul_mem (inv_mem a.2) b.2
    rw [← QuotientGroup.out_eq' x, ← QuotientGroup.out_eq' y, QuotientGroup.eq]
    exact ⟨_, m, (Tr.eq_iff S).2 (by simp [part_part, part_eq_iff.2 (a.1.trans b.1.symm)])⟩
  filter_upwards [eventually_ge_atTop (Set.finite_iUnion fun i => (k i).finite).toFinset] with E l x n e
  by_contra ne
  exact n (l ((Set.Finite.mem_toFinset _).2 (Set.mem_iUnion.2 ((r.cover _ ne).imp fun _ m => ⟨e, m⟩))))

theorem KernelTermsIn.zetaKernel_of_kernelTermsIn {E} (h : KernelTermsIn (U := U) S z f E) (Φ) (la : _ → R) :
    X.zetaKernel S U Φ la f z = ∑ x ∈ E, (la (X.cls z.1 / X.cls x.out) * Cv.term X S Φ 1 z.1 z.2 x.out) • f x.out := by
  rw [Side.zetaKernel, finsum_eq_sum_of_support_subset (s := E)]
  · exact Finset.sum_congr rfl fun x _ => by rw [Cv.term]; split_ifs <;> simp [mul_assoc]
  · exact support_subset_iff'.2 fun x n => ite_eq_right_iff.2 fun e => by rw [h x n e, smul_zero]

variable [NeZero N] {c : Ker N N K R} {la : (Af K)ˣ → R}

variable (S la) in
abbrev pair (f : GA K N → W) := mulAt R (pt S) (X.zetaKernel S (cong p K N) stdTest la f)

variable (S la A) in
def pull (𝒮 : Submodule R (GA K N → W)) := Sys.pairing ((scal N X S).sys (fib K N N) (X.sys 𝒮 A)) (X.sys 𝒮 A) (X.corr N 𝒮 A) (pair X S la)
  ((scal N X S).lift _ _ (dimX K N) (X.fund N N) Vx.g · 1)

variable {X} (h : X.IsStdZ S c la) (le : T ⊆ S) (hA : X.IsSupp S A)
include h le hA

theorem pair_mem (m : f ∈ coef T (cong p K N) π) {ψ} (k : ψ ∈ (scal N X S).fns R) : pair X S la f ψ ∈ schwartzTensor _ (coef T (cong p K N) π) := by
  obtain ⟨π, e⟩ := exists_coef (π := π) le h.lev.finite h.lv₁
  obtain ⟨U, lv, big, inv⟩ := exists_level X k
  have e' : coef S U π = coef S (cong p K N) π := le_antisymm
    (fun f m => ⟨m.1, fun u k a => by simpa [part_part] using m.2.1 _ (big u k) a, m.2.2⟩) fun f m => ⟨m.1, fun u k => m.2.1 u (lv.le k), m.2.2⟩
  have t := Side.IsZetaDatum.isTransfer (U₁ := U) (π := π) { h with lv₁ := lv, inv := fun u m => h.inv u (lv.le m) } subset_rfl hA
  have := QuotientGroup.discreteTopology lv.isOpen
  have fin := (k.2.1.isCompact.image (QuotientGroup.continuous_mk (N := U))).finite_of_discrete
  rw [e, ← e']
  convert Submodule.sum_smul_mem _ (t := fin.toFinset) (fun x => ψ x.out) fun x _ => t.sub [.plain 1] (by simp) f (e.le m) [x.out • (U : Set (GA K N))]
  ext z
  by_cases n : X.zetaKernel S (cong p K N) stdTest la f z = 0; simp [mulAt_apply, Set.indicator, n]
  obtain ⟨g, r⟩ := rel_of_ne X n
  have l : X.zetaLattice S U (.plain 1) z = pt S z • (U : Set (GA K N)) := by simpa [pt_eq r] using r.zetaLattice_eq_smul (U := U) X (.plain 1) z.1
  obtain ⟨u, e⟩ := QuotientGroup.mk_out_eq_mul U (pt S z)
  simp only [mulAt_apply, Finset.sum_apply, Pi.smul_apply, Set.indicator, Set.mem_setOf_eq, List.map_cons, List.map_nil, List.singleton_inj, l, leftCoset_eq_iff,
    ← QuotientGroup.eq, QuotientGroup.out_eq', smul_ite, smul_zero, Finset.sum_ite_eq, e, inv _ u.2]
  by_cases n : ψ (pt S z) = 0; simp [n]
  rw [if_pos (fin.mem_toFinset.2 ⟨_, subset_closure n, rfl⟩)]

variable (π)

theorem isPairing : Sys.IsPairing ((scal N X S).sys (fib K N N) (X.sys (coef T (cong p K N) π) A)) (X.sys (coef T (cong p K N) π) A)
    (X.corr N (coef T (cong p K N) π) A) (pair X S la) := by
  have t := h.isTransfer (π := π) le hA
  refine ⟨Scal.valid _ Cut.valid_fib t.base, t.base, X.correspondenceSystem_valid t.base, rfl, fun _ _ => rfl,
    fun s n => ⟨fun a i b j => by rw [pair, (t.lin s n).add a i b j, map_add], fun r a i => by rw [pair, (t.lin s n).smul r a i, map_smul]⟩,
    fun γ s _ b m r ψ _ => funext fun z => ?_, fun s b r ψ m _ _ k => pair_mem h le hA m ((Scal.mem_sub _).1 k).1, fun s b r ψ m n o k nu z hz => ?_⟩
  · rw [mulAt_apply, ← t.eqv γ.1 γ.2 default b m]
    show ψ _ • (_ : R) • X.zetaKernel _ _ _ _ b (X.mv γ⁻¹ z) = (_ : R) • ψ (pt S (X.mv γ⁻¹ z)) • X.zetaKernel _ _ _ _ b (X.mv γ⁻¹ z)
    by_cases n : X.zetaKernel S (cong p K N) stdTest la b (X.mv γ⁻¹ z) = 0; simp [n]
    rw [pt_mv X (rel_of_ne X n).choose_spec]; exact smul_comm ..
  by_cases e : ψ = 0; simp [e]
  have := t.isPull.null s b m (s.map (X.zetaLattice S (cong p K N) · z)) r n (((Scal.mem_sub _).1 k).2 e) (List.forall_mem_map.2 o)
    (nu.imp_left ((Scal.mem_null _).1 · e)) z (by simpa only [Prod.map_id, List.map_id] using hz)
  rw [Set.indicator_of_mem (by rfl)] at this
  exact Submodule.smul_mem _ _ this

theorem zeta_eq : X.zeta S c la (X.sys (coef T (cong p K N) π) A) = Sys.cap _ _ forget (dimX K N) (push c) ∘ₗ pull X S A la _ := Sys.hom_ext fun s _ f m => by
  have P := isPairing π h le hA
  refine (((h.isTransfer le hA).isCo h.ker.1 (Sys.isCo_of _)).1.desc_of m).trans (.trans ?_ (Scal.desc_pairing _ (X.isFund N N) (framed X) P
    (e := pt S) (k := X.zetaKernel S (cong p K N) stdTest la) (ℓ' := X.zetaLattice S (cong p K N)) (fun _ _ _ => rfl) (by ext; simp [Side.zetaKernel])
    (fun b z j n => zetaLattice_cong_eq X (rel_of_ne X n).choose_spec j) ((X.isCocycle_push P.base h.ker).isCo P.valid P.base (Sys.isCo_of _)) m).symm)
  simp only [Side.transfer, Prod.map_id, List.map_id]; rfl

end ArtinAllFields.Cx.ZetaPairing
