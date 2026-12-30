import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Extension.Jets
import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Extension.Radicial

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Carrier.Extend
open RamanujanBound Variety Filter
variable {k : Type} [Field k] [IsAlgClosed k] [hp : Fact (ringChar k).Prime] {X : Variety k} [X.Projective]
  {a b m m' : X.A} {n n' e : ℕ} {x η : X.Point} {v : X.Coords k} {S T : Set X.Point} {g g' : X.G} {θ : X.A →+ X.A} {f : Jets X}
  {P : Submodule X.A (Jets X)} {K : Type} [Field K] [Algebra X.A K] {h : K}

def cartier (θ : X.A →+ X.A) : Jets X →+ Jets X := (θ.compLeft ℕ).compLeft _

theorem Near.cartier (h : Near S f (n + e) (a ^ ringChar k ^ e) m) (c : IsCartier e θ) : Near S (cartier θ f) n a (θ m) :=
  fun v z => (h v z).mono fun _ p => by have := c.mem p; rwa [map_sub, c] at this

def reach {d} (B : X.ConeBasis (ringChar k) d) (g : X.G) : Set X.G :=
  {l | ∃ (e : ℕ) (α : Fin d → Fin (ringChar k ^ e)), ringChar k ^ e • l + ∑ i, (α i : ℕ) • (B.v i).deg = g}

theorem finite_reach {d} (B : X.ConeBasis (ringChar k) d) (g) : (reach B g).Finite := by
  have : Module.Finite ℤ X.G := Module.Finite.iff_addGroup_fg.2 inferInstance
  let c := (Module.finBasis ℤ X.G).equivFun
  let N (j) := |c g j| + ∑ i, |c (B.v i).deg j|
  refine ((Set.Finite.pi' fun j => Set.finite_Icc (-N j) (N j)).preimage c.injective.injOn).subset fun l ⟨e, α, h⟩ j => abs_le.1 ?_
  have pos := pow_pos hp.out.pos e
  generalize ringChar k ^ e = Q at α h pos
  have : (Q : ℤ) * c l j = c g j - ∑ i, (α i : ℕ) * c (B.v i).deg j := by simp [← h]
  have a := (congrArg abs this).trans_le ((abs_sub ..).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs ..)))
  simp only [abs_mul, Nat.abs_cast] at a
  refine le_of_mul_le_mul_left (a.trans ?_) (by omega)
  rw [mul_add, Finset.mul_sum]
  gcongr
  exacts [le_mul_of_one_le_left (abs_nonneg _) (by omega), (Fin.is_lt _).le]

theorem IsFormal.cartier (h : IsFormal S g f) {d} (B : X.ConeBasis (ringChar k) d) (α : Fin d → Fin (ringChar k ^ e)) :
    Same S (cartier ((B.dual e).θ α) f) 0 ∨ ∃ l, ringChar k ^ e • l + ∑ i, (α i : ℕ) • (B.v i).deg = g ∧
      IsFormal S (l + B.s.deg) (cartier ((B.dual e).θ α) f) := by
  have this (n) (x : X.Point) : ∃ s : X.Form, s.val ∉ x.ideal ∧ ∃ m ∈ X.deg (ringChar k ^ e • s.deg + g),
      Near S (Extend.cartier ((B.dual e).θ α) f) n s.val ((B.dual e).θ α m) := by
    obtain ⟨s, ne, m, d, p⟩ := h (n + e) x
    obtain ⟨Q, eq⟩ := Nat.exists_eq_add_one.2 (pow_pos hp.out.pos e)
    exact ⟨s, ne, _, X.mul_mem (X.pow_mem s.mem Q) d (by rw [eq]; module), Near.cartier (by rw [eq, pow_succ]; exact p.mul_left _) ((B.dual e).θ_mul α)⟩
  by_cases! z : ∃ l, ringChar k ^ e • l + ∑ i, (α i : ℕ) • (B.v i).deg = g
  · obtain ⟨l, rfl⟩ := z
    exact .inr ⟨l, rfl, fun n x => have ⟨s, ne, m, d, p⟩ := this n x
      ⟨s, ne, _, by rw [← add_assoc]; exact B.θ_mem α (by rwa [smul_add, add_assoc]), p⟩⟩
  · refine .inl fun n v mem => ?_
    obtain ⟨s, ne, m, d, p⟩ := this n v.pt
    rw [B.θ_zero α d fun l e => z (l - s.deg) (by rw [smul_sub, sub_add_eq_add_sub, e, add_sub_cancel_left])] at p
    exact (p v mem).mono fun _ p => error_cancel ((v.mem_pt s.mem).not.1 ne) (by simpa using p)

theorem sum_cartier {d} (B : X.ConeBasis (ringChar k) d) (e) (f : Jets X) : B.s.val ^ ringChar k ^ e • f =
    ∑ α : Fin d → Fin (ringChar k ^ e), (∏ i, B.v i ^ (α i : ℕ)).val • cartier ((B.dual e).θ α) f ^ ringChar k ^ e := by
  ext v N
  simpa [smallMonomial, mul_comm, cartier] using ((B.dual e).sum_θ (f v N)).symm

def powers (P : Submodule X.A (Jets X)) (n : ℕ) : Submodule X.A (Jets X) := .span _ ((· ^ ringChar k ^ n) '' P)

theorem IsCartier.mem_powers (c : IsCartier n θ) (h : f ∈ powers P n) : cartier θ f ∈ P := by
  suffices ∀ b : X.A, cartier θ (b • f) ∈ P by simpa using this 1
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨f, h, rfl⟩ := h
    intro b; convert P.smul_mem (θ b) h using 1
    ext v N; exact (congrArg θ (mul_comm ..)).trans ((c ..).trans (mul_comm ..))
  | zero => simp
  | add _ _ _ _ p q => intro b; rw [smul_add, map_add]; exact add_mem (p b) (q b)
  | smul a _ _ p => intro b; rw [smul_smul]; exact p _

theorem fractions_pow (h : f ∈ fractions x g P) (t : X.Form) (n) :
    t.val • f ^ ringChar k ^ n ∈ fractions x (ringChar k ^ n • g + t.deg) (powers P n) := by
  obtain ⟨s, ne, m, d, h⟩ := h
  refine ⟨s ^ ringChar k ^ n, mt (x.isPrime.mem_of_pow_mem _) ne, _, X.mul_mem t.mem (X.pow_mem d (ringChar k ^ n)) (by rw [Form.deg_pow]; module), ?_⟩
  convert (powers P n).smul_mem t.val (Submodule.subset_span ⟨_, h, rfl⟩) using 1
  ext v N
  change s.val ^ _ * (t.val * f v N ^ _) - t.val * _ = t.val * (X.frobenius (ringChar k) n).ring (s.val * f v N - m)
  rw [map_sub, frobenius_ring, frobenius_ring]; ring

structure Graph (η : X.Point) (T : Set X.Point) (K : Type) [Field K] [Algebra X.A K] where
  pairs : Subalgebra X.A (Jets X × K)
  ker : RingHom.ker (algebraMap X.A K) = η.ideal
  unique {h : K} : (0, h) ∈ pairs → h = 0
  zero {f : Jets X} : Same T f 0 → (f, 0) ∈ pairs
  poles : X.G → Submodule X.A K
  fg (g : X.G) : (poles g).FG
  out {g : X.G} {f : Jets X} : IsFormal T g f → ∃ h, (f, h) ∈ pairs ∧ h ∈ poles g ∧
    (∀ (a m : X.A) l, a • h = algebraMap _ _ m → X.O.proj l a • h = algebraMap X.A _ (X.O.proj (l + g) m)) ∧
      ∀ v : X.Coords k, ∃ s m, v.eval s ≠ 0 ∧ Near (T ∩ {v.pt}) f 0 s m ∧ Vanishes (RingHom.ker v.eval) (s • h - algebraMap _ _ m)

theorem isMaximal_ker (v : X.Coords k) : (RingHom.ker v.eval).IsMaximal := RingHom.ker_isMaximal_of_surjective _ fun c => ⟨_, v.eval.commutes c⟩

theorem Vanishes.value (p : Vanishes (RingHom.ker v.eval) (a • h - algebraMap _ _ m)) (ne : v.eval a ≠ 0) :
    ∃ c, Vanishes (RingHom.ker v.eval) (h - algebraMap X.A K c) := by
  obtain ⟨c, z⟩ : ∃ c, m - a * c ∈ RingHom.ker v.eval := ⟨algebraMap k _ (v.eval m / v.eval a), by simp [mul_div_cancel₀ _ ne]⟩
  refine ⟨c, fun V A => ?_⟩
  have := V.valuation.map_add_lt (p V A) (A.lt z)
  rwa [map_sub (algebraMap X.A K), sub_add_sub_cancel, Algebra.smul_def, map_mul, ← mul_sub, map_mul, A.eq_one (isMaximal_ker v) ne, one_mul] at this

namespace Graph
variable (G : Graph η T K)

def null : Submodule X.A (Jets X) := G.pairs.toSubmodule.comap (.inl ..) ⊓ small (.Ici η ∩ T) 0

theorem mem_null : f ∈ G.null ↔ (f, 0) ∈ G.pairs ∧ f ∈ small (.Ici η ∩ T) 0 := .rfl

theorem eq {h'} (p : (f, h) ∈ G.pairs) (q : (f, h') ∈ G.pairs) : h = h' := sub_eq_zero.1 (G.unique (by simpa using sub_mem p q))

theorem powers_anti (l : n ≤ n') : powers G.null n' ≤ powers G.null n := Submodule.span_mono <| Set.forall_mem_image.2 fun f h => by
  have ne := pow_pos hp.out.pos (n' - n)
  refine ⟨f ^ ringChar k ^ (n' - n), G.mem_null.2 ⟨?_, fun v z => (h.2 v z).mono fun _ p => Ideal.pow_mem_of_mem _ p _ ne⟩, by
    simp only [← pow_mul, pow_sub_mul_pow _ l]⟩
  simpa only [Prod.pow_mk, zero_pow ne.ne'] using pow_mem (G.mem_null.1 h).1 (ringChar k ^ (n' - n))

theorem powers_le : powers G.null n ≤ small (.Ici η ∩ T) n :=
  Submodule.span_le.2 <| Set.forall_mem_image.2 fun _ h v z => (h.2 v z).mono fun _ p => pow_mem_thick (thick_zero.le p) n

variable (nice : Nice (.Ici η))
include nice

theorem mem_fractions (F : IsFormal T g f) (z : η ≤ v.pt) : f ∈ fractions v.pt g G.null := by
  obtain ⟨h, mem, -, hom, val⟩ := G.out F
  obtain ⟨d, B, ne⟩ := v.pt.exists_coneBasis (ringChar k) (nice.2 _ z)
  have := isMaximal_ker v
  have : CharP K (ringChar k) := charP_of_injective_ringHom ((algebraMap X.A K).comp (algebraMap k _)).injective _
  obtain ⟨a, na, m, e⟩ := regular_of_powers (I := RingHom.ker v.eval) (h := h) (ringChar k) (G.ker.trans_le (v.mem_zeros.1 z))
    (S := {x | x ∈ ⨆ l ∈ (finite_reach B g).toFinset, G.poles (l + B.s.deg) ∧ ∃ c, Vanishes (RingHom.ker v.eval) (x - algebraMap X.A K c)})
    ((Submodule.fg_biSup _ _ fun _ _ => G.fg _).of_le (Submodule.span_le.2 fun _ => And.left)) (fun _ => And.right) fun n => by
    refine ⟨B.s.val ^ ringChar k ^ n, mt (Ideal.IsPrime.mem_of_pow_mem inferInstance _) ((v.mem_pt B.s.mem).not.1 ne), ?_⟩
    generalize e : Submodule.span X.A (_ : Set K) = N
    suffices B.s.val ^ ringChar k ^ n • f ∈ (G.pairs.toSubmodule ⊓ N.comap (.snd X.A (Jets X) K)).map (.fst ..) by
      obtain ⟨⟨_, x⟩, ⟨p, q⟩, rfl : _ = _⟩ := this
      rwa [G.eq (G.pairs.smul_mem mem _) p]
    rw [sum_cartier]
    refine sum_mem fun α _ => Submodule.smul_mem _ _ ?_
    obtain z | ⟨l, deg, F⟩ := F.cartier B α
    · exact ⟨_, ⟨G.pairs.pow_mem (G.zero z) (ringChar k ^ n), by simp [hp.out.ne_zero]⟩, rfl⟩
    obtain ⟨h, mem, pole, -, val⟩ := G.out F
    obtain ⟨s, m, ne, -, p⟩ := val v
    exact ⟨_, ⟨G.pairs.pow_mem mem _, e.le (Submodule.subset_span ⟨h, ⟨Submodule.mem_iSup_of_mem l
      (Submodule.mem_iSup_of_mem ((Set.Finite.mem_toFinset _).2 ⟨n, α, deg⟩) pole), p.value ne⟩, rfl⟩)⟩, rfl⟩
  obtain ⟨l, nl⟩ := not_forall.1 (mt (X.O.mem_of_proj_mem (S := v.pt.ideal)) (mt (v.mem_zeros.1 (le_refl v.pt.ideal) a) na))
  replace e := hom a m l e
  refine ⟨⟨l, _, X.O.proj_mem l a⟩, nl, _, X.O.proj_mem _ m, G.mem_null.2 ?_⟩
  dsimp only
  generalize X.O.proj l a = a, X.O.proj (l + g) m = m at e
  refine ⟨by simpa [e] using sub_mem (G.pairs.smul_mem mem a) (G.pairs.algebraMap_mem m), fun v z => ?_⟩
  obtain ⟨b, m', nb, near, p⟩ := val v
  obtain ⟨V, A⟩ := exists_above (K := K) (isMaximal_ker v).ne_top (G.ker.trans_le (v.mem_zeros.1 z.1))
  have : b * m - a * m' ∈ error v 0 := thick_zero.ge <| by_contra fun ne => (Right.mul_lt_one_of_le_of_lt (A.le a) (p V A)).ne <| by
    rw [← A.eq_one (isMaximal_ker v) ne, ← map_mul]; congr 1
    simp only [map_sub, map_mul, ← e, Algebra.smul_def]; ring
  refine (near v ⟨z.2, rfl⟩).mono fun N p => error_cancel nb ?_
  change b * (a * f v N - m) ∈ _
  convert sub_mem (Ideal.mul_mem_left _ a p) this using 1; ring

theorem mem_powers (F : IsFormal T g f) (z : η ≤ v.pt) (n) : f ∈ fractions v.pt g (powers G.null n) := by
  obtain ⟨d, B, ne⟩ := v.pt.exists_coneBasis (ringChar k) (nice.2 _ z)
  suffices B.s.val ^ ringChar k ^ n • f ∈ fractions v.pt (ringChar k ^ n • B.s.deg + g) (powers G.null n) from
    have ⟨s, hs, m, d, h⟩ := this
    ⟨s * B.s ^ ringChar k ^ n, v.pt.isPrime.mul_notMem hs (mt (v.pt.isPrime.mem_of_pow_mem _) ne), m, by rwa [← add_assoc] at d, by rwa [smul_smul] at h⟩
  rw [sum_cartier]
  refine sum_mem fun α _ => ?_
  obtain e | ⟨l, deg, F⟩ := F.cartier B α
  · refine ⟨1, v.pt.ideal.one_notMem, 0, zero_mem _, ?_⟩
    rw [map_zero, sub_zero, smul_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, G.mem_null.2 ⟨G.zero e, by simpa using e.mono Set.inter_subset_right 0⟩, rfl⟩)
  · convert fractions_pow (G.mem_fractions nice F z) _ n using 2
    simp only [← deg, Form.deg_prod, Form.deg_pow, smul_add]; abel

include G in
theorem extend (F : IsFormal T g f) : ∃ f', IsFormal (.Ici η) g f' ∧ Same (.Ici η ∩ T) f' f := by
  choose! f' H using fun (v : X.Coords k) (z : η ≤ v.pt) => exists_limit (v := v) (fun n a m => a • f - algebraMap _ _ m ∈ powers G.null n)
    (fun n => have ⟨s, a, m, _, c⟩ := G.mem_powers nice F z n; ⟨s, a, m, c⟩) fun n n' a b m m' l p q =>
    error_of_near (J := η.ideal) z <| near_of_cartier (nice.2 _ z) fun θ c => G.ker.le <| G.eq (G.pairs.algebraMap_mem _) <|
    (c.mem_powers (P := G.null) (f := algebraMap _ _ (b * m - a * m')) <| by
      convert sub_mem (Submodule.smul_mem _ a (G.powers_anti l q)) (Submodule.smul_mem _ b p) using 1
      simp only [Algebra.smul_def, map_sub, map_mul]; ring).1
  refine ⟨f', .of_coords isClosed_Ici fun n v z => ?_, fun n v z => ?_⟩
  · exact have ⟨s, a, m, b, c⟩ := G.mem_powers nice F z n; ⟨s, a, m, b, fun v z => H v z _ _ _ c⟩
  obtain ⟨s, ne, m, -, c⟩ := G.mem_powers nice F z.1 n
  refine ((H v z.1 _ _ _ c).and (G.powers_le c v z)).mono fun N p => error_cancel ((v.mem_pt s.mem).not.1 ne) ?_
  simpa [mul_sub] using sub_mem p.1 p.2

end Graph
end ArthurParameters.Carrier.Extend
