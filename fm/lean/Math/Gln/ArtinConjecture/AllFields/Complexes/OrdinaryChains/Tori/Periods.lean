import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.TraceDefs
import Gln.ForMathlib.Compatibility.Lemmas
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Euler.TranslationCocycles
noncomputable section
open scoped Classical
open Function Filter Topology
namespace ArtinAllFields.Cx.Tori
open Kron.EulerLocalisation
open Kron (IsTest IsDist)
variable {N V B Q : Type} [AddCommGroup N] [AddAction N V] [AddCommGroup B] (v : V) {n : ℕ}

section
variable {L : AddSubgroup N} {c : List V → B}

theorem ω_not_nodup {ts : List N} (h : ¬ ts.Nodup) : ω v ts c = 0 := by
  induction ts generalizing c with
  | nil => simp at h
  | cons t ts ih => rw [ω_cons]; by_cases m : t ∈ ts; exacts [omega_iota_eq_zero_of_mem _ _ m, ih (by simpa [m] using h)]

theorem exists_omega_update_eq_zsmul_iota (t : Fin n → N) (j) (h : ∀ i ≠ j, t i ∈ L) : ∃ (u : ℤ) (ts : List N), (∀ t ∈ ts, t ∈ L) ∧
    ∀ a (c : List V → B), ω v (.ofFn (update t j a)) c = u • ω v ts (ι a c) := by
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    induction t using Fin.consCases with | _ x t => ?_
    induction j using Fin.cases with
    | zero => exact ⟨1, .ofFn t, List.forall_mem_ofFn_iff.2 fun i => h i.succ i.succ_ne_zero, by simp [ω_cons]⟩
    | succ j =>
      obtain ⟨u, ts, m, e⟩ := ih t j fun i ne => h i.succ (by simpa)
      refine ⟨-u, x :: ts, List.forall_mem_cons.2 ⟨h 0 j.succ_ne_zero.symm, m⟩, fun a c => ?_⟩
      rw [← Fin.cons_update, List.ofFn_cons, ω_cons, e, ω_cons, ι_anti]; simp

theorem exists_alt (hc : c ∈ Z V B L) (n) : ∃ F : L [⋀^Fin n]→ₗ[ℤ] B, ∀ t, F t = ω v (.ofFn (Subtype.val ∘ t)) c := by
  have key (t : Fin n → L) (j) : ∃ f : L →+ B, ∀ a, ω v (.ofFn (Subtype.val ∘ update t j a)) c = f a := by
    obtain ⟨u, ts, m, e⟩ := exists_omega_update_eq_zsmul_iota (B := B) v (Subtype.val ∘ t) j fun i _ => (t i).2
    exact ⟨u • edge v hc m, fun a => by rw [comp_update, e]; rfl⟩
  choose f e using key
  exact ⟨⟨.mk' (fun t => ω v (.ofFn (Subtype.val ∘ t)) c) (by simp only [e, map_add, implies_true]) (by simp only [e, map_zsmul, implies_true]),
    fun t i j e ne => ω_not_nodup v fun h => ne (List.nodup_ofFn.1 h (congrArg Subtype.val e))⟩, fun _ => rfl⟩

theorem alt_det (F : (Fin n → ℤ) [⋀^Fin n]→ₗ[ℤ] B) : ∃ r : B, ∀ a, F a = (Matrix.of a).det • r := by
  let e := Pi.basisFun ℤ (Fin n)
  have : F = e.det.smulRight (F e) := e.ext_alternating fun i h => by
    obtain ⟨σ, rfl⟩ : ∃ σ : Equiv.Perm (Fin n), σ = i := ⟨.ofBijective i h.bijective_of_finite, rfl⟩
    exact (F.map_perm e σ).trans (Eq.trans (by simp [e.det_self]) (AlternatingMap.map_perm _ e σ).symm)
  exact ⟨F e, fun a => (DFunLike.congr_fun this a).trans (congrArg (· • F e) (Pi.basisFun_det_apply a))⟩

theorem alt_congr (F : N [⋀^Fin n]→ₗ[ℤ] B) {q : ℕ} (h : ∀ b : B, q • b = 0) (x y : Fin n → N) : F (q • y + x) = F x := by
  rw [F.map_add_univ, Fintype.sum_eq_single ∅ fun s ne => ?_]
  · simp
  obtain ⟨j, m⟩ := Finset.nonempty_iff_ne_empty.2 ne
  rw [← update_eq_self j (s.piecewise _ _), s.piecewise_eq_of_mem _ _ m, Pi.smul_apply, ← natCast_zsmul (y j), F.map_update_smul, natCast_zsmul, h]
end

variable [AddCommGroup Q] [TopologicalSpace Q] {L L' L₀ : AddSubgroup Q}

abbrev Lat (L : AddSubgroup Q) : Prop := IsTest .univ (L : Set Q)

structure IsTr (π : N →+ Q) (c : Set Q → List V → B) : Prop where
  dense : DenseRange π
  dist : IsDist .univ c
  closed : ∀ U, IsTest .univ U → D (c U) = 0
  trans : ∀ t U, IsTest .univ U → T t (c U) = c ((π t + ·) ⁻¹' U)

variable [IsTopologicalAddGroup Q] [T2Space Q] {π : N →+ Q} {c : Set Q → List V → B}

theorem lat_of_le (l : Lat L) (le : L' ≤ L) (o : IsOpen (L' : Set Q)) : Lat L' :=
  ⟨l.1.of_isClosed_subset (L'.isClosed_of_isOpen o) le, o, by simp⟩

theorem lat_inf (l : Lat L) (o : IsOpen (L' : Set Q)) : Lat (L ⊓ L') := lat_of_le l inf_le_left (l.2.inter o)

theorem card_cosets {s : Finset (Q ⧸ L')} (h : ∀ x : Q, x ∈ (L : Set Q) ↔ (x : Q ⧸ L') ∈ s) : L'.relIndex L = s.card := by
  have := L.relIndex_ker (QuotientAddGroup.mk' L')
  rw [QuotientAddGroup.ker_mk'] at this
  rw [this, ← Nat.card_eq_finsetCard]
  refine Nat.card_congr (.subtypeEquivRight fun y => ⟨?_, QuotientAddGroup.induction_on y fun x m => ⟨x, (h x).2 m, rfl⟩⟩)
  rintro ⟨x, m, rfl⟩; exact (h x).1 m

theorem relIndex_ne (l : Lat L) (l' : Lat L') : L'.relIndex L ≠ 0 := by
  obtain ⟨s, h⟩ := exists_cosets (lat_inf l' l.2) l (by simp)
  rw [← AddSubgroup.inf_relIndex_right, card_cosets h]
  exact Finset.card_ne_zero_of_mem ((h 0).1 L.zero_mem)

namespace IsTr
variable (h : IsTr π c) {ts : List N}
include h

theorem mem_Z (l : Lat L) : c L ∈ Z V B (L.comap π) :=
  ⟨h.closed _ l, fun _ m => (h.trans _ _ l).trans (congrArg c (Set.ext fun _ => L.add_mem_cancel_left m))⟩

theorem ω_coset (l : Lat L) (m : ∀ t ∈ ts, π t ∈ L) (x : Q ⧸ L) : ω v ts (c (coset x)) = ω v ts (c L) := by
  obtain ⟨a, e : _ = -x⟩ := h.dense.exists_mem_open (test_coset l (-x)).2 (QuotientAddGroup.mk_surjective _)
  rw [← neg_neg x, ← e, coset_neg, ← h.trans _ _ l, ω_T v (h.mem_Z l) m]

theorem ω_cosets (l : Lat L) (m : ∀ t ∈ ts, π t ∈ L) {U : Set Q} {s : Finset (Q ⧸ L)} (k : ∀ x : Q, x ∈ U ↔ (x : Q ⧸ L) ∈ s) :
    ω v ts (c U) = s.card • ω v ts (c L) := by
  simp [(sum_cosets h.dist l k).2, h.ω_coset v l m]

theorem ω_index (l : Lat L) (l' : Lat L') (le : L' ≤ L) (m : ∀ t ∈ ts, π t ∈ L') : ω v ts (c L) = L'.relIndex L • ω v ts (c L') := by
  obtain ⟨s, k⟩ := exists_cosets l' l (by simpa)
  rw [card_cosets k, h.ω_cosets v l' m k]

theorem transfer (l : Lat L) (l' : Lat L') (t : Fin n → N) (j) (m : ∀ i ≠ j, π (t i) ∈ L') (e : L = .zmultiples (π (t j)) ⊔ L') :
    ω v (.ofFn t) (c L) = ω v (.ofFn (update t j (L'.relIndex L • t j))) (c L') := by
  let y : Q ⧸ L' := -(π (t j) : Q ⧸ L')
  have fo : IsOfFinAddOrder y := .neg (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨_, (relIndex_ne l l').bot_lt,
    (QuotientAddGroup.eq_zero_iff _).2 (L'.nsmul_relIndex_mem (e ▸ AddSubgroup.mem_sup_left (AddSubgroup.mem_zmultiples _)))⟩)
  have k (x : Q) : x ∈ (L : Set Q) ↔ (x : Q ⧸ L') ∈ (Finset.range (addOrderOf y)).image (· • y) := by
    have := AddSubgroup.comap_map_eq (QuotientAddGroup.mk' L') (.zmultiples (π (t j)))
    rw [QuotientAddGroup.ker_mk', AddMonoidHom.map_zmultiples] at this
    rw [← fo.mem_zmultiples_iff_mem_range_addOrderOf, AddSubgroup.zmultiples_neg, e, ← this]; rfl
  have inj : Set.InjOn (· • y) (Finset.range (addOrderOf y) : Set ℕ) := Finset.coe_range _ ▸ nsmul_injOn_Iio_addOrderOf
  obtain ⟨u, ts, ms, f⟩ := exists_omega_update_eq_zsmul_iota (B := B) (L := L'.comap π) v t j m
  conv_lhs => rw [← update_eq_self j t]
  rw [f, f, ω_transfer v (h.mem_Z l') ms, card_cosets k, Finset.card_image_of_injOn inj, (sum_cosets h.dist l' k).2, Finset.sum_image inj]
  simp only [h.trans _ _ l', ← coset_neg, map_nsmul, QuotientAddGroup.mk_nsmul, y, smul_neg, Finset.card_range]

end IsTr

variable {p g m : ℕ} [hp : Fact p.Prime] {e : Q →+ Fin g → ℚ_[p]}

variable (e) in
def dt (x : Fin g → Q) : ℚ_[p] := (Matrix.of fun j => e (x j)).det

theorem IsTr.descend (h : IsTr π c) (e : Q →+ Fin g → ℚ_[p]) (l : Lat L) (l' : Lat L') (le : L' ≤ L) (t : Fin g → N) (m : ∀ j, π (t j) ∈ L) :
    ∃ (u : Fin g → N) (k : ℕ), (∀ j, π (u j) ∈ L') ∧ ω v (.ofFn t) (c L) = k • ω v (.ofFn u) (c L') ∧
      L'.relIndex L * dt e (π ∘ t) = k * dt e (π ∘ u) := by
  suffices ∀ s : Finset (Fin g), (∀ j ∉ s, π (t j) ∈ L') → ∃ (u : Fin g → N) (k : ℕ), (∀ j ∉ s, u j = t j) ∧ (∀ j, π (u j) ∈ L') ∧
      ω v (.ofFn t) (c L) = k • ω v (.ofFn u) (c L') ∧ L'.relIndex L * dt e (π ∘ t) = k * dt e (π ∘ u) from
    (this .univ (by simp)).imp fun _ => .imp fun _ => And.right
  intro s hs
  induction s using Finset.induction generalizing L' with
  | empty => exact ⟨t, _, by simp, by simpa using hs, h.ω_index v l l' le (by simpa using hs), rfl⟩
  | insert j s nj ih =>
    let M := AddSubgroup.zmultiples (π (t j)) ⊔ L'
    have ML : M ≤ L := sup_le (AddSubgroup.zmultiples_le.2 (m j)) le
    have lM : Lat M := lat_of_le l ML (AddSubgroup.isOpen_mono le_sup_right l'.2)
    obtain ⟨u, k, u1, u2, u3, u4⟩ := ih lM ML fun i ni => by
      rcases eq_or_ne i j with rfl | ne
      exacts [AddSubgroup.mem_sup_left (AddSubgroup.mem_zmultiples _), AddSubgroup.mem_sup_right (hs i (by simp [*]))]
    have this (i) : ∃ a : ℤ, (i ∉ s → a = 0) ∧ (i ≠ j → π (u i + a • u j) ∈ L') := by
      by_cases mi : i ∈ s
      · obtain ⟨_, ⟨a, rfl⟩, y, my, e⟩ := AddSubgroup.mem_sup.1 (u2 i)
        exact ⟨-a, by simp [mi], fun _ => by simpa [← e, u1 j nj]⟩
      · exact ⟨0, by simp, fun ne => by simpa [u1 i mi] using hs i (by simp [mi, ne])⟩
    choose a a1 a2 using this
    let w (i) := u i + a i • u j
    have w1 (i) (ni : i ∉ s) : w i = t i := by simp [w, a1 i ni, u1 i ni]
    have w2 : dt e (π ∘ w) = dt e (π ∘ u) := Matrix.det_eq_of_forall_row_eq_smul_add_const (a ·) j (by simp [a1 j nj]) (by simp [w])
    have w3 : ω v (.ofFn w) (c M) = ω v (.ofFn u) (c M) := by
      obtain ⟨F, hF⟩ := exists_alt v (h.mem_Z lM) g
      obtain ⟨r, hr⟩ := alt_det (F.compLinearMap (Fintype.linearCombination ℤ fun i => ⟨u i, u2 i⟩))
      have := hr fun i => Pi.single i 1 + a i • Pi.single j 1
      rw [Matrix.det_eq_of_forall_row_eq_smul_add_const (B := .of fun i => Pi.single i 1) a j (a1 j nj) (by intros; rfl), ← hr] at this
      simp only [AlternatingMap.compLinearMap_apply, map_add, map_smul, Fintype.linearCombination_apply_single, one_smul, hF] at this
      exact this
    refine ⟨update w j (L'.relIndex M • w j), k, fun i ni => by rw [update_of_ne (by grind), w1 i (by grind)], fun i => ?_, ?_, ?_⟩
    · rcases eq_or_ne i j with rfl | ne
      · simpa [w1 i nj, u1 i nj] using L'.nsmul_relIndex_mem (u2 i)
      · rw [update_of_ne ne]; exact a2 i ne
    · rw [u3, ← w3, h.transfer v lM l' w j a2 (by rw [w1 j nj])]
    · have : dt e (π ∘ update w j (L'.relIndex M • w j)) = L'.relIndex M * dt e (π ∘ w) := by
        conv_rhs => rw [dt, ← Matrix.updateRow_eq_self (.of _) j, ← Matrix.det_updateRow_smul]
        refine congrArg Matrix.det (Matrix.ext fun i _ => ?_)
        rcases eq_or_ne i j with rfl | ne
        · simp
        · simp [ne]
      rw [this, w2, ← AddSubgroup.relIndex_mul_relIndex L' M L le_sup_right ML]; push_cast
      linear_combination (L'.relIndex M : ℚ_[p]) * u4

def ball (X : Type) [NormedAddCommGroup X] [IsUltrametricDist X] {r : ℚ_[p]} (h : r ≠ 0) : OpenAddSubgroup X :=
  IsUltrametricDist.closedBall_openAddSubgroup X (norm_pos_iff.2 h)

theorem mem_ball {X : Type} [NormedAddCommGroup X] [IsUltrametricDist X] {r : ℚ_[p]} {h : r ≠ 0} {x : X} : x ∈ ball X h ↔ ‖x‖ ≤ ‖r‖ :=
  mem_closedBall_zero_iff

theorem pow_ne (n : ℕ) : (p : ℚ_[p]) ^ n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp.1.ne_zero)

theorem toZModPow_eq_zero {z : ℤ_[p]} : PadicInt.toZModPow n z = 0 ↔ ‖(z : ℚ_[p])‖ ≤ ‖(p : ℚ_[p]) ^ n‖ := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow, Padic.norm_p_pow]; rfl

section
variable (ad : IsAdic p e)
include ad

theorem mem_of_wild (l : Lat L) {x : Q} (h : p ^ n • x ∈ L) (k : e x ∈ L.map e) : x ∈ L := by
  obtain ⟨y, m, ey⟩ := k
  obtain ⟨a, a1, a2⟩ := ad.tame ⟨L, l.2⟩ (x - y) (by simp [ey])
  have a3 : a • x ∈ L := by simpa [smul_sub] using L.add_mem a2 (L.nsmul_mem m a)
  obtain ⟨u, w, uw⟩ := ((hp.1.coprime_iff_not_dvd.2 a1).pow_left n).isCoprime
  rw [← one_zsmul x, ← uw, add_smul, mul_smul, mul_smul, natCast_zsmul, natCast_zsmul]
  exact add_mem (zsmul_mem h _) (zsmul_mem a3 _)

theorem exists_ball (l : Lat L) : ∃ n : ℕ, ∀ y, ‖y‖ ≤ ‖(p : ℚ_[p]) ^ n‖ → y ∈ L.map e := by
  obtain ⟨r, r0, h⟩ := Metric.isOpen_iff.1 (ad.quot.isOpenMap _ l.2) 0 (L.map e).zero_mem
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one r0 (Padic.norm_p_lt_one (p := p))
  exact ⟨n, fun y le => h (mem_ball_zero_iff.2 (le.trans_lt (by rwa [norm_pow])))⟩

theorem continuous_auxiliaryTorusMap : Continuous (dt e) := Continuous.matrix_det (continuous_pi fun j => ad.quot.continuous.comp (continuous_apply j))

theorem exists_near (de : DenseRange π) (l : Lat L) {x : Fin g → Q} (m : ∀ j, x j ∈ L) (ne : dt e x ≠ 0) :
    ∃ t : Fin g → N, (∀ j, π (t j) ∈ L) ∧ ‖dt e (π ∘ t)‖ = ‖dt e x‖ := by
  obtain ⟨t, t1, t2⟩ := (DenseRange.piMap fun _ : Fin g => de).exists_mem_open ((isOpen_set_pi Set.finite_univ fun _ _ => l.2).inter
    ((IsUltrametricDist.isOpen_sphere 0 (norm_ne_zero_iff.2 ne)).preimage (continuous_auxiliaryTorusMap ad))) ⟨x, fun j _ => m j, by simp⟩
  exact ⟨t, fun j => t1 j trivial, mem_sphere_zero_iff_norm.1 t2⟩

theorem exists_basis (de : DenseRange π) (l : Lat L) : ∃ t : Fin g → N, (∀ j, π (t j) ∈ L) ∧ dt e (π ∘ t) ≠ 0 ∧
    ∀ x ∈ L, ∃ a : Fin g → ℤ_[p], e x = ∑ j, (a j : ℚ_[p]) • e (π (t j)) := by
  obtain ⟨n, hn⟩ := exists_ball ad l
  choose y y1 y2 using fun j => hn (Pi.single j (p ^ n)) (Pi.norm_single _).le
  have ny : dt e y ≠ 0 := by
    rw [dt, show Matrix.of (fun j => e (y j)) = .diagonal fun _ => (p : ℚ_[p]) ^ n by ext; simp [y2, Pi.single_apply, Matrix.diagonal_apply, eq_comm]]
    simp [hp.1.ne_zero]
  obtain ⟨x, x1, x2⟩ := (isCompact_pi_infinite fun _ : Fin g => l.1).exists_isMaxOn ⟨y, y1⟩ (continuous_auxiliaryTorusMap ad).norm.continuousOn
  have nx : 0 < ‖dt e x‖ := (norm_pos_iff.2 ny).trans_le (x2 y1)
  obtain ⟨t, t1, t2⟩ := exists_near ad de l x1 (norm_pos_iff.1 nx)
  have nt := norm_pos_iff.1 (t2 ▸ nx)
  refine ⟨t, t1, nt, fun z m => ?_⟩
  obtain ⟨a, ha⟩ := Matrix.vecMul_surjective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 nt.isUnit) (e z)
  replace ha := ha.symm.trans (Matrix.vecMul_eq_sum _ _)
  refine ⟨fun j => ⟨a j, ?_⟩, ha⟩
  have le : ‖dt e (update (π ∘ t) j z)‖ ≤ ‖dt e x‖ := x2 ((forall_update_iff _ fun _ x => x ∈ L).2 ⟨m, fun i _ => t1 i⟩)
  have : dt e (update (π ∘ t) j z) = a j • dt e (π ∘ t) := by
    conv_rhs => rw [dt, ← Matrix.det_updateRow_sum, ← ha]
    exact congrArg Matrix.det (comp_update e _ j z)
  rwa [this, norm_smul, t2, mul_le_iff_le_one_left nx] at le

variable (h : IsTr π c) (div : Surjective fun x : N => p • x) (nil : ∀ b : B, p ^ m • b = 0)
include h div nil

theorem exists_coords (l : Lat L) (n : ℕ) : ∃ (M : Matrix (Fin g) (Fin g) ℚ_[p]) (F : (Fin g → ℤ) [⋀^Fin n]→ₗ[ℤ] B), (∀ j, M j ∈ L.map e) ∧
    ∀ t : Fin n → N, (∀ j, π (t j) ∈ L) → ∃ a : Matrix (Fin n) (Fin g) ℤ_[p], (Matrix.of fun j => e (π (t j))) = a.map PadicInt.Coe.ringHom * M ∧
      ω v (.ofFn t) (c L) = F fun i j => (a i j).appr m := by
  obtain ⟨u, u1, -, u2⟩ := exists_basis ad h.dense l
  obtain ⟨F, hF⟩ := exists_alt v (h.mem_Z l) n
  refine ⟨.of fun j => e (π (u j)), F.compLinearMap (Fintype.linearCombination ℤ fun j => ⟨u j, u1 j⟩), fun j => ⟨_, u1 j, rfl⟩, fun t mt => ?_⟩
  choose a ha using fun i => u2 _ (mt i)
  refine ⟨.of a, by ext; simp [ha, Matrix.mul_apply]; rfl, ?_⟩
  choose y hy using fun i => div.iterate m (t i - ∑ j, (a i j).appr m • u j)
  simp only [smul_iterate] at hy
  have my (i) : π (y i) ∈ L := by
    refine mem_of_wild ad l (n := m) ?_ ?_
    · rw [← map_nsmul, hy]; exact (L.comap π).sub_mem (mt i) (sum_mem fun j _ => (L.comap π).nsmul_mem (u1 j) _)
    choose b hb using fun j => Ideal.mem_span_singleton.1 ((a i j).appr_spec m)
    have : e (π (y i)) = ∑ j, (b j : ℚ_[p]) • e (π (u j)) := by
      refine smul_right_injective _ (pow_ne (p := p) m) ?_
      have := congrArg (fun x => e (π x)) (hy i)
      simp only [map_nsmul, map_sub, map_sum, ha, ← Finset.sum_sub_distrib, ← Nat.cast_smul_eq_nsmul ℚ_[p], ← sub_smul, Nat.cast_pow] at this
      simp only [this, Finset.smul_sum, smul_smul]
      exact Finset.sum_congr rfl fun j _ => congrArg (fun z : ℤ_[p] => (z : ℚ_[p]) • e (π (u j))) (hb j)
    rw [this]
    refine sum_mem fun j _ => PadicInt.denseRange_natCast.induction_on (p := fun z : ℤ_[p] => (z : ℚ_[p]) • e (π (u j)) ∈ L.map e) (b j)
      ((l.1.image ad.quot.continuous).isClosed.preimage (by fun_prop)) fun k => ?_
    rw [PadicInt.coe_natCast, Nat.cast_smul_eq_nsmul]
    exact (L.map e).nsmul_mem ⟨_, u1 j, rfl⟩ _
  rw [AlternatingMap.compLinearMap_apply, ← alt_congr F nil _ fun i => ⟨y i, my i⟩, hF]
  congr 3; ext i
  simp [hy, Fintype.linearCombination_apply]

theorem ω_eq_zero (l : Lat L) (ne : n ≠ g) (t : Fin n → N) (mt : ∀ j, π (t j) ∈ L) : ω v (.ofFn t) (c L) = 0 := by
  rcases ne.lt_or_gt with lt | lt
  · obtain ⟨φ, φ0, φ1⟩ := Submodule.exists_le_ker_of_lt_top (.span ℚ_[p] (Set.range fun j => e (π (t j))))
      (Submodule.lt_top_of_finrank_lt_finrank ((finrank_range_le_card _).trans_lt (by simpa)))
    obtain ⟨x, x1, x2⟩ : ∃ x ∈ L, φ (e x) ≠ 0 := by
      by_contra! k
      exact φ0 (LinearMap.ker_eq_top.1 (Submodule.eq_top_of_nonempty_interior' _
        ⟨0, mem_interior.2 ⟨_, Set.image_subset_iff.2 k, ad.quot.isOpenMap _ l.2, (L.map e).zero_mem⟩⟩))
    let M := (ball ℚ_[p] (mul_ne_zero (pow_ne m) x2)).comap (φ.toAddMonoidHom.comp e) (φ.continuous_on_pi.comp ad.quot.continuous)
    have mM (y) : y ∈ M.1 ↔ ‖φ (e y)‖ ≤ ‖p ^ m * φ (e x)‖ := mem_closedBall_zero_iff
    rw [h.ω_index v l (lat_inf l M.2) inf_le_left (List.forall_mem_ofFn_iff.2 fun j => ⟨mt j, (mM _).2 (by
      rw [φ1 (Submodule.subset_span ⟨j, rfl⟩), norm_zero]; positivity)⟩)]
    have := (mM _).1 ((L ⊓ M.1).nsmul_relIndex_mem x1).2
    rw [map_nsmul, map_nsmul, nsmul_eq_mul, norm_mul, norm_mul, mul_le_mul_iff_left₀ (norm_pos_iff.2 x2), ← PadicInt.coe_natCast,
      ← toZModPow_eq_zero, map_natCast, ZMod.natCast_eq_zero_iff] at this
    obtain ⟨k, hk⟩ := this
    rw [hk, mul_smul, nil]
  · obtain ⟨M, F, -, k⟩ := exists_coords v ad h div nil l n
    obtain ⟨a, -, k⟩ := k t mt
    obtain rfl : F = 0 := (Pi.basisFun ℤ _).ext_alternating fun f inj => absurd (Fintype.card_le_of_injective f inj) (by simpa)
    exact k

theorem period [Module ℤ_[p] B] (l₀ : Lat L₀) (int : ∀ x ∈ L₀, ‖e x‖ ≤ 1) (t₀ : Fin g → N) (m₀ : ∀ j, π (t₀ j) ∈ L₀) (one : ‖dt e (π ∘ t₀)‖ = 1)
    (l : Lat L) (t : Fin g → N) (mt : ∀ j, π (t j) ∈ L) : ∃ z : ℤ_[p],
    z * dt e (π ∘ t₀) * L.relIndex L₀ = dt e (π ∘ t) * L₀.relIndex L ∧ ω v (.ofFn t) (c L) = z • ω v (.ofFn t₀) (c L₀) := by
  have l₁ := lat_inf l l₀.2
  obtain ⟨n, hn⟩ := exists_ball ad l₁
  let O := (ball (Fin g → ℚ_[p]) (pow_ne (p := p) n)).comap e ad.quot.continuous
  have mO (y) : y ∈ O.1 ↔ ‖e y‖ ≤ ‖(p : ℚ_[p]) ^ n‖ := mem_closedBall_zero_iff
  let M := L ⊓ L₀ ⊓ O.1
  have lM : Lat M := lat_inf l₁ O.2
  have i1 : (O.1 ⊓ L₀).relIndex L₀ ∣ (p ^ n) ^ g := by
    let z (x : L₀) (j) : ℤ_[p] := ⟨e x j, (norm_le_pi_norm _ j).trans (int x x.2)⟩
    let f : L₀ →+ Fin g → ZMod (p ^ n) := .mk' (fun x j => PadicInt.toZModPow n (z x j)) fun x y => funext fun j =>
      (congrArg _ (Subtype.ext (congrFun (e.map_add x y) j))).trans (map_add _ (z x j) (z y j))
    have : O.1.addSubgroupOf L₀ = f.ker := AddSubgroup.ext fun x => (mO x).trans <| (pi_norm_le_iff_of_nonneg (norm_nonneg _)).trans
      (funext_iff.trans (forall_congr' fun j => toZModPow_eq_zero (z := z x j))).symm
    rw [AddSubgroup.inf_relIndex_right, AddSubgroup.relIndex, this, AddSubgroup.index_ker]
    exact f.range.card_addSubgroup_dvd_card.trans (by simp)
  have i2 : ¬ p ∣ M.relIndex (O.1 ⊓ L₀) := fun dv => by
    have := Nat.finite_of_card_ne_zero (relIndex_ne (inf_comm L₀ O.1 ▸ lat_inf l₀ O.2) lM)
    obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' p dv
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨x1, x2⟩ := addOrderOf_eq_prime_iff.1 hx
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at x1
    obtain ⟨y, y1, y2⟩ := hn _ ((mO _).1 x.2.1)
    exact x2 ((QuotientAddGroup.eq_zero_iff _).2 (mem_of_wild ad lM (n := 1) (by rwa [pow_one]) ⟨y, ⟨y1, (mO _).2 (y2 ▸ (mO _).1 x.2.1)⟩, y2⟩))
  obtain ⟨A, F, A1, A2⟩ := exists_coords v ad h div nil lM g
  have i3 : ‖A.det‖ ≤ ‖(M.relIndex L₀ : ℚ_[p])‖ := by
    rw [← AddSubgroup.relIndex_mul_relIndex M (O.1 ⊓ L₀) L₀ (fun _ m => ⟨m.2, m.1.2⟩) inf_le_right, Nat.cast_mul, norm_mul,
      Padic.norm_natCast_eq_one_iff.2 (hp.1.coprime_iff_not_dvd.2 i2), one_mul]
    trans ‖(((p ^ n) ^ g : ℕ) : ℚ_[p])‖
    · rw [Matrix.det_apply]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun σ _ => ?_
      rw [norm_units_zsmul, norm_prod]
      refine (Finset.prod_le_prod₀ (g := fun _ => ‖(p : ℚ_[p]) ^ n‖) (by simp) fun j _ => ?_).trans (by simp)
      obtain ⟨y, y1, y2⟩ := A1 (σ j)
      exact y2 ▸ (norm_le_pi_norm _ j).trans ((mO _).1 y1.2)
    · obtain ⟨k, hk⟩ := i1
      rw [hk, Nat.cast_mul, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)
  obtain ⟨r, hr⟩ := alt_det F
  have key {L} (l : Lat L) (le : M ≤ L) (t : Fin g → N) (mt : ∀ j, π (t j) ∈ L) :
      ∃ z : ℤ_[p], M.relIndex L * dt e (π ∘ t) = z * A.det ∧ ω v (.ofFn t) (c L) = z • r := by
    obtain ⟨u, k, u1, u2, u3⟩ := h.descend v e l lM le t mt
    obtain ⟨a, a1, a2⟩ := A2 u u1
    refine ⟨k * a.det, ?_, ?_⟩
    · rw [u3, dt]; erw [a1, Matrix.det_mul, ← RingHom.map_det, ← mul_assoc]; rfl
    · rw [u2, a2, hr, mul_smul, Nat.cast_smul_eq_nsmul, ← Int.cast_smul_eq_zsmul ℤ_[p]]
      congr 1
      obtain ⟨w, hw⟩ : (p : ℤ_[p]) ^ m ∣ ((Matrix.of fun i j => ((a i j).appr m : ℤ)).det : ℤ) - a.det := by
        rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.sub_mem_ker_iff, map_intCast, Int.cast_det, RingHom.map_det]
        exact congrArg Matrix.det (Matrix.ext fun i j => Int.cast_natCast _)
      rw [← sub_eq_zero, ← sub_smul, hw, mul_smul, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, nil]
  obtain ⟨z, z1, z2⟩ := key l (fun _ m => m.1.1) t mt
  obtain ⟨u, u1, u2⟩ := key l₀ (fun _ m => m.1.2) t₀ m₀
  have un : IsUnit u := PadicInt.isUnit_iff.2 (le_antisymm u.2 (by
    have := congrArg norm u1
    rw [norm_mul, norm_mul, one] at this
    have pos := norm_pos_iff.2 ((Nat.cast_ne_zero (R := ℚ_[p])).2 (relIndex_ne l₀ lM))
    show 1 ≤ ‖(u : ℚ_[p])‖
    nlinarith [mul_le_mul_of_nonneg_left i3 (norm_nonneg (u : ℚ_[p]))]))
  obtain ⟨w, rfl⟩ := un.dvd (a := z)
  refine ⟨w, mul_left_cancel₀ (Nat.cast_ne_zero.2 (relIndex_ne l₁ lM)) ?_, by rw [z2, u2, mul_comm, mul_smul]⟩
  rw [← AddSubgroup.relIndex_mul_relIndex M (L ⊓ L₀) _ inf_le_left (by simp)] at z1 u1
  rw [AddSubgroup.inf_relIndex_left L] at z1; rw [AddSubgroup.inf_relIndex_right] at u1
  push_cast at z1 u1
  linear_combination (w : ℚ_[p]) * u1 - z1

end
end ArtinAllFields.Cx.Tori
