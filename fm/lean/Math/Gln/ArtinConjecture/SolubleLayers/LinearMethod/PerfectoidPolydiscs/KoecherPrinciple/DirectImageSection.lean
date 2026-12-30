import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Depth.Sections
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.SoftComplexes.Leray
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces
open C.Rec
namespace KoecherPrinciple₂
open AlexanderSpanierDeRhamCochain DepthOfSections
variable {p : ℕ} [Fact p.Prime] {R S : Type} [CommRing R] [Algebra ℂ_[p] R] [CommRing S] [Algebra ℂ_[p] S]
  (f : R →ₐ[ℂ_[p]] S) (X : Set (Pt p S)) (P : Set (Pt p R)) (n : ℤ) (e : Set (Pt p R) → AlexanderSpanierDeRhamCochain p S)

structure Sec : Prop where
  deep : ∀ V ⊆ P, ∀ m, IsDeepSpace V m → IsDeepSpace (above f X V) (m + n)
  closed : ∀ V ⊆ P, IsCompact V → (small 0).Closed (above f X V) n (e V)
  compat : ∀ V ⊆ P, IsCompact V → ∀ V' ⊆ V, IsCompact V' → (small 0).Exact (above f X V') n (e V - e V')

def HasSectionNormLt (x : Pt p R) (r : ℝ) : Prop := (small r).Exact (above f X {x}) n (e {x})

def below (w : Pt p R → ℝ) : Cx (Pt p R) (AlexanderSpanierDeRhamCochain p R) := { small 0 with reg := (weighted w).null }

variable {f X P n e} {V C : Set (Pt p R)} {x : Pt p R} {r : ℝ} {w : Pt p R → ℝ} {k : ℤ} {W : AlexanderSpanierDeRhamCochain p R}

theorem fib (m : x ∈ V) : above f X V ∩ Pt.comap f ⁻¹' {x} = above f X {x} := by
  rw [above, Set.inter_assoc, ← Set.preimage_inter, Set.inter_singleton_of_mem m]; rfl

theorem of_null {𝒞 : Cx (Pt p R) (AlexanderSpanierDeRhamCochain p R)} (d : W ∈ 𝒞.deg k) (h : 𝒞.NullOn V W) : 𝒞.Exact V k W := ⟨d, 0, SoftComplexes.chain_zero, by rwa [map_zero, sub_zero]⟩

theorem mul_over {E : AlexanderSpanierDeRhamCochain p S} (c : (small 0).Closed (above f X C) n E) (sub : V ⊆ C) :
    SoftComplexes.Over (small 0) (small 0) V (above f X V) id (Pt.comap f) n ((AddMonoidHom.mulRight E).comp (AlexanderSpanierDeRhamCochain.map f).toAddMonoidHom) := by
  have le : above f X V ⊆ above f X C := fun _ m => ⟨m.1, sub m.2⟩
  refine ⟨fun {k a} h => ?_, fun _ h y m => (reg_mul_small (c.reg y (le m.1)) (small_map (h _ ⟨m.1.2, m.2⟩))).2, fun {k a} h y m => ?_⟩
  · obtain ⟨A, a1, a2, a3⟩ := h.supp; obtain ⟨B, b1, b2, b3⟩ := c.supp
    refine ⟨deg_mul (deg_map h.deg) c.deg, fun y m => reg_mul (reg_map (h.reg _ m.2)) (c.reg y (le m)), B ∩ Pt.comap f ⁻¹' A,
      fun y m => ⟨(b1 m.1).1, a1 m.2⟩, b2.inter_right (a2.isClosed.preimage (Pt.continuous_comap f)), fun y m => ?_⟩
    obtain i | i := not_and_or.1 m.2
    exacts [(reg_mul_small (reg_map (h.reg _ m.1.2)) (b3 y ⟨le m.1, i⟩)).1, (reg_mul_small (c.reg y (le m.1)) (small_map (a3 _ ⟨m.1.2, i⟩))).2]
  change D (AlexanderSpanierDeRhamCochain.map f a * E) - AlexanderSpanierDeRhamCochain.map f (D a) * E ∈ _
  rw [D_mul (deg_map h.deg), D_map, add_sub_cancel_left, ← smul_mul_assoc]
  exact (reg_mul_small (reg_smul (reg_map (h.reg _ m.2)) _) (c.closed y (le m))).1

theorem mul_exact {E : AlexanderSpanierDeRhamCochain p S} (sub : V ⊆ P) (c : (small 0).Closed P k W) (z : deRhamComplex.NullOn (P \ V) W) (h : (small 0).Exact (above f X V) n E) :
    (small 0).Exact (above f X P) (k + n) (AlexanderSpanierDeRhamCochain.map f W * E) := by
  obtain ⟨d, b, ⟨b1, b2, B, B1, B2, B3⟩, e⟩ := h
  have rg (y) (m : y ∈ above f X V) := reg_map (c.reg _ (sub m.2))
  have nl (y) (m : y ∈ above f X P \ above f X V) := null_map (z _ ⟨m.1.2, fun h => m.2 ⟨m.1.1, h⟩⟩)
  refine ⟨deg_mul (deg_map c.deg) d, (-1 : ℂ_[p]) ^ k • AlexanderSpanierDeRhamCochain.map f W * b, SoftComplexes.chain_extend (isSoft_small le_rfl) (U := above f X V) (fun _ m => ⟨m.1, sub m.2⟩)
    ⟨add_sub_assoc k n 1 ▸ deg_mul (deg_smul (deg_map c.deg) _) b1, fun y m => reg_mul (reg_smul (rg y m) _) (b2 y m), B, B1, B2,
      fun y m => (reg_mul_small (reg_smul (rg y m.1) _) (B3 y m)).1⟩ fun y m => small_of_null (null_mul (null_smul (nl y m) _) _), fun y m => ?_⟩
  change _ - D _ ∈ _
  by_cases i : y ∈ above f X V; swap
  · exact small_of_null (sub_mem (null_mul (nl y ⟨m, i⟩) _) (null_D (null_mul (null_smul (nl y ⟨m, i⟩) _) _)))
  rw [smul_mul_assoc, map_smul, D_mul (deg_map c.deg), smul_add, smul_smul, ← mul_zpow, neg_mul_neg, one_mul, one_zpow, one_smul, sub_add_eq_sub_sub_swap,
    ← mul_sub, ← mul_smul_comm, D_map]
  exact sub_mem (reg_mul_small (rg y i) (e y i)).1 (reg_mul_small (reg_smul (b2 y i) _) (small_map (c.closed _ m.2))).2

namespace Sec
variable (h : Sec f X P n e)
include h

theorem low (sub : V ⊆ P) (r0 : 0 < r) (x j) (hj : j < n) : (small r).Vanishes (above f X V ∩ Pt.comap f ⁻¹' {x}) j := by
  by_cases m : x ∈ V; swap; · exact fun a c => of_null c.deg fun _ i => (m (i.2 ▸ i.1.2)).elim
  rw [fib m]
  refine (h.deep {x} (by simpa using sub m) 0 ⟨fun _ _ => ⟨_, subset_rfl, isCompact_singleton, self_mem_nhdsWithin⟩, fun r r0 j hj a c => ?_⟩).2 r r0 j (by omega)
  obtain rfl : a = 0 := ((isSoft_small r0.le).deg_neg j hj).le c.deg
  exact .zero

variable (hC : IsCompact C) (sub : C ⊆ P)
include hC sub

theorem lt_iff (m : x ∈ C) (r0 : 0 < r) : HasSectionNormLt f X n e x r ↔ (small r).Exact (above f X {x}) n (e C) := by
  have := exact_mono le_rfl r0.le (h.compat C sub hC {x} (by simpa) isCompact_singleton)
  exact ⟨fun a => by simpa using this.add a, fun a => by simpa [HasSectionNormLt] using a.sub this⟩

theorem exists_lt : ∃ r > 0, ∀ x ∈ C, HasSectionNormLt f X n e x r := by
  obtain ⟨⟨d, reg, B, s, hB, z⟩, -⟩ := h.closed C sub hC
  obtain ⟨r, r0, b⟩ := bounded hB d fun x m => reg x (s m)
  exact ⟨r, r0, fun x m => (h.lt_iff hC sub m r0).2 (of_null d fun y i => (em _).elim (b y) fun o => small_mono (z y ⟨((fib m).ge i).1, o⟩) le_rfl r0.le)⟩

theorem max (d : IsDeepSpace V 1) (o : OpenIn V C) {a : R} (r0 : 0 < r) (pos : ∀ x ∈ C, 0 < x a) (bd : ∀ x ∈ C \ V, HasSectionNormLt f X n e x (r / x a)) (m : x ∈ C) :
    HasSectionNormLt f X n e x (r / x a) := by
  have S := isSoft_small (p := p) (R := S) r0.le
  have sp := (h.deep C sub 0 ⟨fun _ _ => ⟨_, subset_rfl, hC, self_mem_nhdsWithin⟩, fun r r0 j hj a c => by
    obtain rfl : a = 0 := ((isSoft_small r0.le).deg_neg j hj).le c.deg
    exact .zero⟩).1
  obtain ⟨O, o, rfl⟩ := o
  have cl : ClosedIn (above f X (C \ O)) (above f X C) := ⟨_, o.isClosed_compl.preimage (Pt.continuous_comap f), (Set.inter_assoc _ _ _).symm⟩
  obtain ⟨B, B1, hB⟩ := (hC.bddAbove_image (Pt.continuous_val a).continuousOn).exists_ge 1
  have c := closed_fn (F := .X (f a)) (fun y m => bdd_mono (bdd_var _) (hB _ ⟨_, m.2, rfl⟩)) (one_pos.trans_le B1) le_rfl (h.closed C sub hC)
  rw [mul_zero] at c; replace c := closed_mono le_rfl r0.le c
  have e1 := S.exact_of_fibres (sp.closedIn cl) (Pt.continuous_comap f) (h.low (Set.diff_subset.trans sub) r0) (c.restrict cl) fun x => by
    by_cases m : x ∈ C \ O; swap; · exact of_null c.deg fun _ i => (m (i.2 ▸ i.1.2)).elim
    have a0 := pos x m.1
    rw [fib m, ← mul_div_cancel₀ r a0.ne']
    exact exact_fn (by rintro y ⟨-, rfl⟩; exact bdd_var _) a0 (by positivity) ((h.lt_iff hC sub m.1 (by positivity)).1 (bd x ⟨m.1, (m.2 ·.2)⟩))
  have df : above f X C \ above f X (C \ O) = above f X (C ∩ O) := by ext; simp +contextual [above, iff_def]
  have e2 := (SoftComplexes.exact_of_closed S sp cl (df ▸ (h.deep _ (Set.inter_subset_left.trans sub) 1 d).2 r r0 n (by omega)) c e1).restrict (SoftComplexes.fibre (Pt.continuous_comap f) x)
  have a0 := pos x m
  rw [fib m] at e2; rw [h.lt_iff hC sub m (by positivity), div_eq_inv_mul]
  have e3 := exact_fn (F := .inv (x a / 2) (f a)) (by rintro y ⟨-, rfl⟩; exact bdd_inv (half_pos a0) (half_lt_self a0)) (inv_pos.2 a0) r0.le e2
  rw [← mul_assoc, ← map_mul, mul_comm (CylinderFunction.inv _ _)] at e3
  refine exact_unit e3 (h.closed C sub hC).deg ?_
  rintro y ⟨-, rfl⟩; exact (ev_fr (x := y) (half_pos a0) (half_lt_self a0)).mono fun u h => (h.2 _).trans (div_self h.1)

variable (w0 : ∀ x, 0 ≤ w x) (lsc : LowerSemicontinuous w) (bd : ∀ x ∈ P, 0 < w x ∧ HasSectionNormLt f X n e x (w x)⁻¹) (k0 : 0 ≤ k)
include w0 lsc bd k0

theorem small_mul (VC : V ⊆ C) (hV : IsSpace V) (hX : IsSpace (above f X V)) (c : (below w).Closed V k W) :
    (small 1).Exact (above f X V) (k + n) (AlexanderSpanierDeRhamCochain.map f W * e C) := by
  have s := isSoft_weighted w0 lsc
  have soft : (below w).IsSoft := { isSoft_small le_rfl with d_reg := s.d_null, le := fun x _ h => small_mono h le_rfl (w0 x), isOpen_reg := s.isOpen_null, cut_reg := s.cut_null }
  have ch {k a} (c : (below w).Chain V k a) : (small 0).Chain V k a := ⟨c.deg, fun x m => s.le x (c.reg x m), c.supp⟩
  have o := mul_over (h.closed C sub hC) VC
  have t : SoftComplexes.Over (below w) (small 1) V (above f X V) id (Pt.comap f) n _ := ⟨fun c => chain_mono le_rfl zero_le_one (o.chain (ch c)),
    fun c z y m => small_mono (o.null (ch c) z y m) le_rfl zero_le_one, fun c y m => small_mono (o.d (ch c) y m) le_rfl zero_le_one⟩
  have cone {x j a} (m : x ∈ V) (c : (below w).Closed (V ∩ id ⁻¹' {x}) j a) : a - form (a.val x []) - D (AlexanderSpanierCochain₃.cone x a) ∈ (small 0).null x ∧ a.val x [] ∈ Form.deg j :=
    ⟨cone_D a x ▸ AlexanderSpanierCochain₃.loc_cone (c.closed x ⟨m, rfl⟩), by simpa using c.deg.2 x []⟩
  refine t.kills soft (isSoft_small zero_le_one) hV hX continuous_id (Pt.continuous_comap f) (s := 0) (fun x j hj a c => ?_)
    (fun x j hj => h.low (VC.trans sub) one_pos x j (by omega)) (fun x a c' c => ?_) k0 c
  · by_cases m : x ∈ V; swap; · exact of_null c.deg fun _ i => (m (i.2 ▸ i.1)).elim
    obtain ⟨z, d⟩ := cone m c; have rg := c.reg x ⟨m, rfl⟩
    rw [Set.preimage_id, Set.inter_singleton_of_mem m]
    refine ⟨c.deg, AlexanderSpanierCochain₃.cone x a, ⟨AlexanderSpanierCochain₃.deg_cone c.deg x, forall_eq.2 (AlexanderSpanierCochain₃.loc_cone rg), _, subset_rfl, isCompact_singleton, fun _ m => (m.2 m.1).elim⟩, forall_eq.2 ?_⟩
    have := add_mem z (Calc.loc_form (ω := a.val x []) ⟨(val_mem rg).1, 0, one_pos, by simp [Form.body_of_deg d hj.ne']⟩)
    rwa [sub_right_comm, sub_add_cancel] at this
  by_cases m : x ∈ V; swap; · exact of_null (t.chain c').deg fun _ i => (m (i.2 ▸ i.1.2)).elim
  obtain ⟨z, d⟩ := cone m c; obtain ⟨pos, lt⟩ := bd x (sub (VC m))
  have b := bdd_of_small (r := w x) (Calc.loc_form (val_mem (c.reg x ⟨m, rfl⟩))) pos.le
  rw [show AlexanderSpanierCochain₃.cone x a = 0 from (soft.deg_neg _ (by simp)).le (AlexanderSpanierCochain₃.deg_cone c.deg x), map_zero, sub_zero] at z
  obtain ⟨F, hF⟩ : ∃ F, form (a.val x []) = fn F := ⟨_, congrArg form (Form.fn_body d).symm⟩
  rw [hF] at z b
  have := exact_fn (F := .rename f F) (by rintro y ⟨-, rfl⟩; rw [← map_fn]; exact bdd_map b) pos (by positivity) ((h.lt_iff hC sub (VC m) (by positivity)).1 lt)
  rw [mul_inv_cancel₀ pos.ne', ← fib m, ← map_fn] at this
  have dg := (t.chain c').deg; rw [zero_add] at dg ⊢
  refine SoftComplexes.exact_congr this dg ?_
  rintro y ⟨i, rfl⟩
  have := (reg_mul_small ((h.closed C sub hC).reg y ⟨i.1, VC m⟩) (small_map (neg_mem z))).2
  rw [neg_sub, map_sub, sub_mul] at this; exact small_mono this le_rfl zero_le_one

theorem product (hP : IsSpace P) (hX : IsSpace (above f X P)) (c : (small 0).Closed P k W) (z : deRhamComplex.NullOn (P \ C) W) (ex : (weighted w).Exact P k W) :
    (small 1).Exact (above f X P) (k + n) (AlexanderSpanierDeRhamCochain.map f W * e C) := by
  have s := isSoft_weighted w0 lsc; have s0 := isSoft_small (p := p) (R := R) le_rfl
  have oP : OpenIn P P := ⟨_, isOpen_univ, by simp⟩
  obtain ⟨-, b, ⟨b1, b2, B, B1, B2, B3⟩, ex⟩ := ex
  obtain ⟨O, nb, cl, cp, le⟩ := exists_cut hP oP B2 B1
  obtain ⟨A, nA, -, cA, lA⟩ := exists_cut hP oP (hC.union cp) (Set.union_subset sub le)
  rw [← subset_interior_iff_mem_nhdsSet] at nA
  have z' : deRhamComplex.NullOn (P \ (P ∩ interior A)) W := fun x m => z x ⟨m.1, fun i => m.2 ⟨m.1, nA (.inl i)⟩⟩
  have cb : (small 0).Chain (P ∩ interior A) (k - 1) ((weighted w).cut O b) := ⟨s.cut_deg _ _ _ b1, fun x m => s.cut_reg _ _ _ (b2 x m.1), P ∩ O,
    fun _ m => ⟨m.1, nA (.inr m)⟩, cp, fun x m => s0.cut_out _ _ _ fun i => m.2 ⟨m.1.1, cl.closure_subset i⟩⟩
  have cd := SoftComplexes.closed_d s0 cb
  have c' := Cx.Closed.sub ⟨s0.chain_open ⟨_, isOpen_interior, rfl⟩ c.toChain fun x m => small_of_null (z' x m), fun x m => c.closed x m.1⟩ cd
  have VC := Set.inter_subset_inter_right P (interior_subset (s := A))
  have oX : OpenIn (above f X (P ∩ interior A)) (above f X P) := ⟨_, (isOpen_interior (s := A)).preimage (Pt.continuous_comap f), (Set.inter_assoc _ _ _).symm⟩
  have e1 := h.small_mul cA lA w0 lsc bd k0 VC (hP.openIn ⟨_, isOpen_interior, rfl⟩) (hX.openIn oX) ⟨⟨c'.deg, fun x m => by
    rw [← sub_add_sub_cancel W ((small 0).d b), ← map_sub]
    refine add_mem (ex x m.1) (s.d_null _ _ ?_); by_cases i : x ∈ B
    exacts [SoftComplexes.cut_in s _ (mem_nhdsSet_iff_forall.1 nb x i), sub_mem (B3 x ⟨m.1, i⟩) (s.cut_null _ _ _ (B3 x ⟨m.1, i⟩))], c'.supp⟩, c'.closed⟩
  have e2 : (small 1).Exact _ _ (_ + AlexanderSpanierDeRhamCochain.map f _ * e _) :=
    e1.add (exact_mono le_rfl zero_le_one ((mul_over (h.closed _ lA cA) VC).exact s0 cd.toChain ⟨cd.deg, _, cb, fun _ _ => by rw [sub_self]; exact zero_mem _⟩))
  rw [← add_mul, ← map_add, sub_add_cancel] at e2
  have := ((isSoft_small zero_le_one).exact_extend oX e2 fun y m => small_of_null (null_mul (null_map (z' _ ⟨m.1.2, fun i => m.2 ⟨m.1.1, i⟩⟩)) _)).sub
    (exact_mono le_rfl zero_le_one (mul_exact sub c z (h.compat _ lA cA C (fun _ m => VC ⟨sub m, nA (.inl m)⟩) hC)))
  rwa [mul_sub, sub_sub_cancel] at this

end Sec
end KoecherPrinciple₂
end ArtinSoluble.L.BerkovichSpaces
