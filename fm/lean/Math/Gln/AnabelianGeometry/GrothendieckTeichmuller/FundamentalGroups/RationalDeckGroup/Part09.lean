import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.RationalDeckGroup.Twist
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.RationalLemmas.Part10
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.RationalLemmas.Part16
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.RationalDeckGroup.Centre
noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups
namespace PadicSections.GrothendieckTeichmullerTheory.R

theorem affine_mul₂ (g h : M2) (t s : Fin 2 → ProfiniteIntegerRing₂) :
    aff g t * aff h s = aff (g * h) (t ᵥ* h + s) := by
  ext1 i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [aff, Matrix.mul_apply, Fintype.sum_sum_type, fromBlocks, vecMul, dotProduct]

theorem exists_affine_inverse (h : M2) (t : Fin 2 → ProfiniteIntegerRing₂) (hu : IsUnit h) :
    ∃ h' t', aff h' t' * aff h t = 1 ∧ aff h t * aff h' t' = 1 := by
  obtain ⟨u, rfl⟩ := hu
  have a : aff (↑u⁻¹) (-t ᵥ* (↑u⁻¹ : M2)) * aff u t = 1 := by
    rw [affine_mul₂, vecMul_vecMul, Units.inv_mul, vecMul_one, neg_add_cancel]
    exact fromBlocks_one
  exact ⟨_, _, a, mul_eq_one_comm.1 a⟩

theorem eq_affine_neg_one_of_intertwine (h : M2) (t q : Fin 2 → ProfiniteIntegerRing₂) (Z : M3) (hu : IsUnit h)
    (H : aff h (2 • t) * Z = aff (-1) (2 • q) * aff h (2 • t)) :
    Z = aff (-1) (2 • (q ᵥ* h + 2 • t)) := by
  obtain ⟨h', t', a, -⟩ := exists_affine_inverse h (2 • t) hu
  have b : aff h (2 • t) * Z = aff h (2 • t) * aff (-1) (2 • (q ᵥ* h + 2 • t)) := by
    rw [H, affine_mul₂, affine_mul₂, vecMul_neg, vecMul_one]
    congr 1
    · simp
    · simp only [two_smul, add_vecMul]; abel
  rw [← one_mul Z, ← a, mul_assoc, b, ← mul_assoc, a, one_mul]

theorem affine_neg_one_mul_self (t : Fin 2 → ProfiniteIntegerRing₂) : aff (-1) t * aff (-1) t = 1 := by
  rw [affine_mul₂, vecMul_neg, vecMul_one, neg_add_cancel, neg_mul_neg, one_mul]
  exact fromBlocks_one

theorem onePointMonodromy_co : UniformizationAuxStatement := by
  refine ⟨fun g t h r => affine_mul₂ g h t r, fromBlocks_one, fun g t h r H => ?_, fun g t H => ?_⟩
  · exact ⟨Matrix.ext fun i j => congrFun (congrFun H (.inl i)) (.inl j),
      funext fun j => congrFun (congrFun H (.inr ())) (.inl j)⟩
  · refine affine_eq_one_of_commute g t (fun s => ?_) ?_
    · simpa [oo] using (H 1 s).eq
    · simpa [oo] using (H (-1) 0).eq

theorem mem_fundamentalGroup_of_isClusterTwist {J : Type} {A : Set J} {a : M J} {g} (h : IsClusterTwist A a g) : g ∈ ProfiniteFundamentalGroup a := by
  obtain ⟨b, γ, -, t, ht, rfl⟩ := h
  exact mem_Pi.2 (P.mul (P.mul ht (P.map mk (cls_mem γ))) (P.inv ht))

theorem monodromy_one (e : El) (x : X Unit) : e.om x () 1 = 1 := by
  have h := (e.omega_compatibility _ x ()).2 1 (one_mem _) 1 (one_mem _)
  obtain ⟨g, t, hu, -, hA⟩ := exists_monodromy_eq_affine e Unit x () 1 (one_mem _)
  obtain ⟨h', t', a, -⟩ := exists_affine_inverse g (2 • t) hu
  rw [one_mul, hA] at h
  have := congrArg (aff h' t' * ·) h
  simp only [← mul_assoc, a, one_mul] at this
  rw [hA, ← this]

theorem tr_diag_map_mul (B : Fam) {J : Type} (c y z : G (M J)) :
    tr B c c (y * z) = tr B c c y * tr B c c z := by
  simp only [tr, map_mul]; group

theorem tr_diag_mem_pi {m B} (S : Sys m B) {J : Type} [Finite J] {a : M J} {c} (hc : c ∈ ProfiniteFundamentalGroup a) {y}
    (hy : y ∈ ProfiniteFundamentalGroup a) : tr B c c y ∈ ProfiniteFundamentalGroup a :=
  mul_mem (mul_mem hc (mem_Pi.2 ((S.bij J a a).1 (mem_Pi.1 hy)))) (inv_mem hc)

theorem exists_pu_tr_diag_eq {m B} (S : Sys m B) {J : Type} [Finite J] {a : M J} {c} (hc : c ∈ ProfiniteFundamentalGroup a) (u : J) {z}
    (hz : IsPointPushingLoop a u z) : ∃ y, IsPointPushingLoop a u y ∧ tr B c c y = z := by
  obtain ⟨y, hy, e⟩ := (S.bij J a a).2.2 (mem_Pi.1 (mul_mem (mul_mem (inv_mem hc) hz.1) hc))
  refine ⟨y, ⟨mem_Pi.2 hy, ?_⟩, by rw [tr, e]; group⟩
  obtain ⟨d, -, hd⟩ := S.forgetAux J _ (.subtype fun i => i ≠ u) a
  have h := hd y (mem_Pi.2 hy)
  rw [e, map_mul, map_mul, hz.2, map_inv, mul_one, inv_mul_cancel] at h
  refine (S.bij _ _ _).2.1 (P.map _ hy) (P.one _) ?_
  rw [map_one]
  exact conj_eq_one_iff.1 h.symm

theorem monodromy_transport_reflection (L : BaseFacts) {m B} (S : Sys m B) (e : El) (x : X Unit) {c} (hc : c ∈ ProfiniteFundamentalGroup (e.Wm _ x))
    {A g} (h : IsClusterTwist A (e.Wm _ x) g) {p : Fin 2 → ProfiniteIntegerRing₂} (hp : e.om x () g = aff (-1) (2 • p)) :
    ∃ p' : Fin 2 → ProfiniteIntegerRing₂, (∀ n, (2 : ProfiniteIntegerRing₂) ∣ p' n - p n) ∧ e.om x () (tr B c c g) = aff (-1) (2 • p') := by
  obtain ⟨c', hc', e1⟩ := S.tw _ A _ g h
  have hg := mem_fundamentalGroup_of_isClusterTwist h
  have hd := inv_mem (mul_mem hc hc')
  have ht := tr_diag_mem_pi S hc hg
  have a1 : (c * c')⁻¹ * tr B c c g = lp g m * (c * c')⁻¹ := by rw [tr, e1]; group
  have hl : lp g m ∈ ProfiniteFundamentalGroup (e.Wm _ x) := (mul_mem_cancel_right hd).1 (a1 ▸ mul_mem hd ht)
  have k0 := K0_of_Lib L
  have k := (k4_of_lib_k0_k2_co L k0 (secondRationalLemma_of_discreteSetFilling L k0 (k1_of_lib_k0 L k0) (DF_of_Lib L)) onePointMonodromy_co e Unit x () g hg).2.2.2
    (by rw [(e.omega_compatibility _ x ()).2 _ hg _ hg, hp, affine_neg_one_mul_self]) m
  have a2 := congrArg (e.om x ()) a1
  obtain ⟨A, t, hu, h2, hA⟩ := exists_monodromy_eq_affine e Unit x () _ hd
  rw [(e.omega_compatibility _ x ()).2 _ hd _ ht, (e.omega_compatibility _ x ()).2 _ hl _ hd, hA, k, hp] at a2
  refine ⟨_, fun n => ?_, eq_affine_neg_one_of_intertwine A t _ _ hu a2⟩
  have : ∀ n, (p ᵥ* A + 2 • t) n - p n =
      p 0 * (A 0 n - (1 : M2) 0 n) + p 1 * (A 1 n - (1 : M2) 1 n) + 2 * t n := by
    rw [Fin.forall_fin_two]; constructor <;> simp [vecMul, dotProduct, Fin.sum_univ_two] <;> ring
  rw [this]
  exact (((h2 0 n).mul_left _).add ((h2 1 n).mul_left _)).add (dvd_mul_right _ _)

theorem monodromy_transport_eq_one_of_squaredTwists (L : BaseFacts) {m B} (S : Sys m B) (e : El) (x : X Unit) {c} (hc : c ∈ ProfiniteFundamentalGroup (e.Wm _ x))
    {y} (hy : y ∈ ncl (ProfiniteFundamentalGroup (e.Wm _ x)) (SquaredTwists e x)) : e.om x () (tr B c c y) = 1 := by
  have mu : ∀ y ∈ ProfiniteFundamentalGroup (e.Wm _ x), ∀ z ∈ ProfiniteFundamentalGroup (e.Wm _ x), e.om x () (tr B c c (y * z)) =
      e.om x () (tr B c c y) * e.om x () (tr B c c z) := fun y hy z hz => by
    rw [tr_diag_map_mul, (e.omega_compatibility _ x ()).2 _ (tr_diag_mem_pi S hc hy) _ (tr_diag_mem_pi S hc hz)]
  have on : e.om x () (tr B c c 1) = 1 := by simp [tr, monodromy_one]
  have ct : Continuous (tr B c c) := by unfold tr; fun_prop
  have hcl : IsClosed ((ProfiniteFundamentalGroup (e.Wm _ x) : Set _) ∩ (fun y => e.om x () (tr B c c y)) ⁻¹' {1}) :=
    ((e.omega_compatibility _ x ()).1.comp ct.continuousOn fun y hy => tr_diag_mem_pi S hc hy).preimage_isClosed_of_isClosed
      (Subgroup.isClosed_topologicalClosure _) isClosed_singleton
  refine (closure_minimal (fun g hg => ?_) hcl hy).2
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨h, hh, _, ⟨w, g, hg, rfl⟩, rfl⟩ := hg
    have hp := mem_fundamentalGroup_of_isClusterTwist hg
    have h2 := pow_mem hp 2
    obtain ⟨p, -, e1⟩ := monodromy_twist_eq_reflection L e x w g hg
    obtain ⟨p', -, e2⟩ := monodromy_transport_reflection L S e x hc hg e1
    refine ⟨mul_mem (mul_mem hh h2) (inv_mem hh), ?_⟩
    change e.om x () (tr B c c _) = 1
    rw [mu _ (mul_mem hh h2) _ (inv_mem hh), mu _ hh _ h2, sq, mu _ hp _ hp, e2, affine_neg_one_mul_self, mul_one,
      ← mu _ hh _ (inv_mem hh), mul_inv_cancel, on]
  | one => exact ⟨one_mem _, on⟩
  | mul a b _ _ ha hb =>
    refine ⟨mul_mem ha.1 hb.1, (mu _ ha.1 _ hb.1).trans ?_⟩
    rw [show e.om x () (tr B c c a) = 1 from ha.2, show e.om x () (tr B c c b) = 1 from hb.2, one_mul]
  | inv a _ ha =>
    refine ⟨inv_mem ha.1, ?_⟩
    have := mu _ (inv_mem ha.1) _ ha.1
    rw [inv_mul_cancel, on, show e.om x () (tr B c c a) = 1 from ha.2, mul_one] at this
    exact this.symm

theorem commute_of_intertwining_relations {N : Type} [Monoid N] {A A' u u' v w w' s s' : N} (a1 : A' * A = 1) (a2 : A * A' = 1)
    (u1 : u' * u = 1) (u2 : u * u' = 1) (h1 : A * w' = w * A) (h2 : A * s' = s * A)
    (h3 : s * u = u * w) (h4 : s' * v = v * w') : Commute (u' * A * v * A') w := by
  have b1 : A' * w = w' * A' := by
    rw [← mul_one w, ← a2, ← mul_assoc w, ← h1, ← mul_assoc, ← mul_assoc, a1, one_mul]
  have b2 : u' * s = w * u' := by
    rw [← mul_one s, ← u2, ← mul_assoc s, h3, ← mul_assoc, ← mul_assoc, u1, one_mul]
  calc u' * A * v * A' * w = u' * (A * ((v * w') * A')) := by simp only [mul_assoc, b1]
    _ = (u' * s) * (A * v * A') := by
      rw [← h4, ← mul_assoc A, ← mul_assoc A, h2]; simp only [mul_assoc]
    _ = w * (u' * A * v * A') := by rw [b2]; simp only [mul_assoc]

end PadicSections.GrothendieckTeichmullerTheory.R
