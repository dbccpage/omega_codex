import Gln.GaussianModel.Arakelov.Currents.CycleModels.ClosedFormFunctional
import Gln.GaussianModel.Varieties.CycleClasses.Duality

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
noncomputable section
namespace Arakelov.Current
open Filter Topology Function Finset MulOpposite GaussianFoundations.Laurent Locus
open QuaternionForms hiding mean
open GaussianFoundations (Site)
open GaussianVarieties (Qbar Germs Blocks Problem Embedded Λ Factor)
open GaussianVarieties.Jets (kos kos_apply)
open RamanujanBound (IsHard)
open Fintype (card)
variable {σ ι A F R E X : Type} [Fintype σ] [Fintype ι] [DecidableEq ι] [Nonempty ι] [CommRing A] [Algebra ℂ A] [OpField F] [OpField R] [Algebra Qbar F] [Algebra Qbar R] [VField E]
  [Algebra Qbar ℂ] {γ : Germs F R} {Y : Locus σ ι A} {τ : Maass.Scale} [Divisible τ]
  {Q : Grid X Y τ} {a : ι → ℚ}

theorem mem_cast {G S M : Type} [SetLike S M] (L : G → S) {a b m} (h : m ∈ L a) (e : a = b) : m ∈ L b := e ▸ h

theorem exists_finite_nodes {K J : Type} [Fintype K] [AddCommGroup J] [Module ℂ J] (e : K → Module.Dual ℂ J) (inj : ∀ f, (∀ v, e v f = 0) → f = 0) :
    ∃ g : K → J, (∀ k v, ‖e v (g k)‖ ≤ 1) ∧ ∀ f, ∑ k, e k f • g k = f := by
  have := FiniteDimensional.of_injective (LinearMap.pi e) ((injective_iff_map_eq_zero _).2 fun f z => inj f (congrFun z))
  obtain ⟨p, g, le, sum⟩ := @exists_nodes K J ⊥ _ _ _ _ e (fun _ => continuous_bot) inj
  have inj : Injective p := fun m n eq => by
    have : Surjective (LinearMap.pi fun n => e (p n)) := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 fun f g eq =>
      (sum f).symm.trans (.trans (sum_congr rfl fun n _ => congr($eq n • _)) (sum g))
    obtain ⟨f, h⟩ := this (·.1)
    exact Fin.ext (Nat.cast_injective ((congrFun h m).symm.trans (.trans (by simp [eq]) (congrFun h n))))
  refine ⟨extend p g 0, fun q v => ?_, fun f => .trans (Fintype.sum_of_injective p inj _ _ (fun q n => by simp [extend_apply' _ _ _ n]) (by simp [inj.extend_apply])).symm (sum f)⟩
  obtain ⟨n, rfl⟩ | n := em (∃ n, p n = q)
  exacts [inj.extend_apply g 0 n ▸ le _ _, by simp [extend_apply' _ _ _ n]]

namespace Grid
variable {κ : Type} [Fintype κ] (x : κ → Finset (Fin (card σ + 1)) × X) (i : τ) (b : (κ × Q.Idx i) × Finset (Fin (card σ + 1)) → A)

def homotopy (c : Finset (Fin (card σ + 1)) → A) : Finset (Fin (card σ + 1)) → A := ∑ k : κ × _, Y.ev (Q.pt (x k.1).2 i k.2) (c (x k.1).1) • fun V => b (k, V)

variable (a) in
def Contracts : Prop := ∀ c : _ → A, (∀ V, c V ∈ Y.deg (τ.N i • (a + #V • 1))) → RamanujanBound.Koszul.d (Y.seq τ · i) c = 0 → RamanujanBound.Koszul.d (Y.seq τ · i) (homotopy x i b c) = c

theorem Sees.exists_homotopy (h : Q.Sees) (l : 1 ≤ a) : ∃ (κ : Type) (_ : Fintype κ) (x : κ → _) (b : ∀ i, (κ × Q.Idx i) × _ → A),
    (∀ ε > 0, ∀ᶠ i in τ.𝒰, ∀ k, Y.Sec (τ.N i • ((a + #k.2 • 1, 0) + MetrisedLineBundle.const ε)) (b i k)) ∧ ∀ᶠ i in τ.𝒰, Contracts a x i (b i) := by
  choose κ fin x h using fun V : Finset (Fin (card σ + 1)) => h (a + #V • 1)
  refine ⟨Sigma κ, inferInstance, _, exists_small _ (P := Contracts a fun k : Sigma κ => (k.1, x k.1 k.2)) fun ε p => ?_⟩
  filter_upwards [(Y.isAxes_seq τ).exact (D := (a, 0) + MetrisedLineBundle.const (ε / 2)) ((positive_degree (sub_nonneg.2 l)).add (.const (ε / 2))).cast _ (half_pos p),
    eventually_all.2 (h · _ (half_pos p))] with i exact h
  let Z := (Submodule.pi .univ fun V => Y.deg (τ.N i • (a + #V • 1))) ⊓ (RamanujanBound.Koszul.d (M := A) (Y.seq τ · i)).ker.restrictScalars ℂ
  obtain ⟨g, le, sum⟩ := exists_finite_nodes (fun k : Sigma κ × Q.Idx i => (Y.ev (Q.pt (x k.1.1 k.1.2) i k.2)).toLinearMap ∘ₗ .proj k.1.1 ∘ₗ Z.subtype) fun f z =>
    Subtype.ext (funext fun V => eq_zero_of_ev (f.2.1 V trivial) (by simpa using h V _ (f.2.1 V trivial) 0 fun k j => norm_le_zero_iff.2 (z (⟨V, k⟩, j))))
  choose b sec eq using fun k => exact (g k).1
    (fun V => ⟨mem_cast Y.deg ((g k).2.1 V trivial) (by ext; simp), fun v => (h V _ ((g k).2.1 V trivial) 1 (fun n j => le k (⟨V, n⟩, j)) v).trans (by simp [mul_comm])⟩) (g k).2.2
  exact ⟨uncurry b, fun k => (sec k.1 k.2).cast, fun c m z => by simpa [homotopy, eq] using congrArg Subtype.val (sum ⟨c, fun V _ => m V, z⟩)⟩

end Grid

namespace Infinite
variable (𝔓 : Infinite τ γ E)

section
variable {c : E} {f : ∀ i, Q.Idx i → A} {w : X → E}

variable (Q c) in
def pairs : AddSubgroup ((∀ i, Q.Idx i → A) × (X → E)) := .ofSub {p | ∀ y, .ofMatrix Q.legs (Q.table p.1 y) ∈ Legs.sized Moderate ∧ p.2 y = 𝔓.vector Q p.1 y * c}
  ⟨0, fun y => by simp [vector, show Q.table 0 y = 0 by ext; simp [Grid.table]]⟩ fun p h q k y => by
    have e : Q.table (p + -q).1 y = Q.table p.1 y - Q.table q.1 y := by ext; simp [Grid.table, sub_eq_add_neg]
    have m := sub_mem (h y).1 (k y).1
    rw [vector, e, map_sub, eq_sub_of_add_eq (𝔓.legs.op_add m (k y).1).symm, sub_add_cancel, sub_mul]
    exact ⟨m, (sub_eq_add_neg ..).symm.trans congr($((h y).2) - $((k y).2))⟩

variable {𝔓}

theorem mul_pairs (h : (f, w) ∈ 𝔓.pairs Q c) {m : X → _} {T} (k : ∀ y, m y ∈ Legs.sized Moderate T) (x : X → X) {g}
    (e : ∀ y, m y * .ofMatrix Q.legs (Q.table f (x y)) = .ofMatrix Q.legs (Q.table g y)) : (g, fun y => 𝔓.legs.op (m y) * w (x y)) ∈ 𝔓.pairs Q c := fun y => by
  rw [vector, ← e, 𝔓.op_mul (k y) (h _).1, mul_assoc]
  exact ⟨Legs.mul_mem (Legs.sized_mono (k y)) (h _).1 RingClosed.mul, congrArg _ (h _).2⟩

theorem mem_pairs : (f, w) ∈ 𝔓.pairs Q c ↔ ∀ y, .ofMatrix Q.legs (Q.table f y) ∈ Legs.sized Moderate ∧ w y = 𝔓.vector Q f y * c := .rfl

attribute [irreducible] pairs

theorem zero_pairs (h : (f, w) ∈ 𝔓.pairs Q c) (z : ∀ᶠ i in τ.𝒰, ∀ k, f i k = 0) : w = 0 := funext fun y => (mem_pairs.1 h y).2.trans <| mul_eq_zero_of_left
  ((congrArg _ (Legs.mk_eq.2 (z.mono fun i h => by simp [show Q.table f y i = 0 by ext; simp [Grid.table, h]]) : _ = Legs.mk 0)).trans 𝔓.legs.op_zero) c

theorem sum_pairs {κ : Type} (s : Finset κ) {t : κ → _} (h : ∀ j, t j ∈ 𝔓.pairs Q c) (p : ∀ i k, f i k = ∑ j ∈ s, (t j).1 i k) (q : w = ∑ j ∈ s, (t j).2) : (f, w) ∈ 𝔓.pairs Q c := by
  rw [show (f, w) = ∑ j ∈ s, t j by ext <;> simp [p, q, Prod.fst_sum, Prod.snd_sum]]; exact sum_mem fun j _ => h j

end

theorem exact_whole (h : Q.Sees) (l : 1 ≤ a) : IsExact (𝔓.space Q.sample).axis (𝔓.mark Q ⊤ · ⊓ whole X E) 1 a := by
  obtain ⟨κ, _, x, b, small, contracts⟩ := h.exists_homotopy l
  have holds k V : Q.Holds ⊤ (a + #V • 1) fun i j => b i ((k, j), V) := ⟨1, (small 1 one_pos).mono fun i h j =>
    ⟨trivial, mem_cast Y.deg (h ((k, j), V)).mem (by ext; simp), fun v => ((h _).le v).trans (by simp)⟩⟩
  let d := kos (𝔓.space Q.sample).axis
  let H : Module.End (𝒪 E)ᵐᵒᵖ (_ → X → E) := .pi fun V => ∑ k, .mulLeft _ (𝔓.vector Q fun i j => b i ((k, j), V)) ∘ₗ .funLeft _ E (fun _ => (x k).2) ∘ₗ .proj (x k).1
  suffices (Submodule.pi .univ fun V => 𝔓.mark Q ⊤ (a + #V • 1)) ≤ ((1 - d * H) * (1 - H * d)).ker from isExact_iff.2 fun z m zero =>
    ⟨H z, fun V _ => by
      rw [LinearMap.pi_apply, LinearMap.sum_apply]
      exact sum_mem fun k _ => ⟨mem_mark (holds k V) _ fun _ => rfl, fun _ => (integers E).mul_mem (𝔓.le_v (c := 0) _ fun _ e ε l =>
        ((small ε l).and e).mono fun _ ⟨h, _, _, e⟩ => e ▸ ((h _).le _).trans (by simp [mul_comm])) ((m _ trivial).2 _)⟩,
      .symm (by simpa [d, zero, sub_eq_zero] using this fun V i => (m V i).1)⟩
  rw [← Submodule.iSup_map_single]
  refine iSup_le fun U => Submodule.map_le_iff_le_comap.2 (mark_le.2 fun f h c => ?_)
  let P (f : ∀ i, Q.Idx i → Finset (Fin (card σ + 1)) → A) (z : _ → X → E) := ∀ V, ((f · · V), z V) ∈ 𝔓.pairs Q c
  have diff {f z} (p : P f z) : P (fun i k => RamanujanBound.Koszul.d (Y.seq τ · i) (f i k)) (d z) := fun V => by
    refine sum_pairs V (fun j => zsmul_mem (mul_pairs (p (V.erase j)) (Q.sample.hom_mem · ((Y.frame τ).mem j).1) id (g := fun i k => Y.seq τ j i * f i k (V.erase j)) fun y => ?_)
      (RamanujanBound.Koszul.sign j V)) (fun _ _ => rfl) (kos_apply (𝔓.space Q.sample).axis z V)
    rw [show Q.sample.hom y ((Y.frame τ).form j) = _ from diag_eq Q.legs _]
    simp only [Grid.sample_pt, extend_comp Q.legs.injective, vary_const, ← map_mul]; congr; ext; simp [Grid.table]
  have hom {f z} (p : P f z) : P (fun i k => Grid.homotopy x i (b i) (f i k)) (H z) := fun V => by
    refine sum_pairs univ (fun k => mul_pairs (p (x k).1) (holds k V).mem (fun _ => (x k).2) (g := fun i n => ∑ j, Y.ev (Q.pt (x k).2 i j) (f i n (x k).1) • b i ((k, j), V)) fun y => ?_)
      (by simp [Grid.homotopy, Fintype.sum_prod_type]) (by rw [LinearMap.pi_apply, LinearMap.sum_apply]; rfl)
    rw [← map_mul]; congr; ext; simp [Grid.table, Matrix.mul_apply, mul_comm]
  have sub {f g z w} (p : P f z) (q : P g w) : P (f - g) (z - w) := fun V => (𝔓.pairs Q c).sub_mem (p V) (q V)
  have p : P (fun i k => Pi.single U (f i k)) (Pi.single U (𝔓.vector Q f · * c)) := fun V => by
    obtain rfl | n := eq_or_ne V U
    · simp only [Pi.single_eq_same]; exact mem_pairs.2 fun y => ⟨Legs.sized_mono (h.mem y), rfl⟩
    · simp only [Pi.single_eq_of_ne n]; exact (𝔓.pairs Q c).zero_mem
  have q := sub p (hom (diff p))
  refine funext fun V => zero_pairs (sub q (diff (hom q)) V) ?_
  filter_upwards [contracts, h.choose_spec, eventually_all.2 fun k => eventually_all.2 (holds k · |>.choose_spec), eventually_all.2 ((Y.isAxes_seq τ).small · 1 one_pos)] with i e f' b' seq
  have mem k V : Pi.single (M := fun _ => A) U (f i k) V ∈ Y.deg (τ.N i • (a + #V • 1)) := by
    rw [Pi.single_apply]; split_ifs with e; exacts [e ▸ (f' k).2.1, zero_mem _]
  have first k := e (RamanujanBound.Koszul.d (Y.seq τ · i) (Pi.single U (f i k))) (fun V => sum_mem fun j m => zsmul_mem
    (mem_cast Y.deg (Locus.mul_mem (seq j).mem (mem k (V.erase j))) (by rw [← card_erase_add_one m]; ext; simp; ring)) _) (RamanujanBound.Koszul.d_d ..)
  have second k := e (Pi.single U (f i k) - Grid.homotopy x i (b i) (RamanujanBound.Koszul.d (Y.seq τ · i) (Pi.single U (f i k))))
    (fun V => sub_mem (mem k V) (by rw [Grid.homotopy, Finset.sum_apply]; exact sum_mem fun _ _ => Submodule.smul_mem _ _ (b' ..).2.1)) (by rw [map_sub, first, sub_self])
  exact fun k => congrFun (sub_eq_zero.2 (second k).symm) V

theorem eventually_free (h : Q.Sees) (T : Sheaf ⟨𝔓.space Q.sample⟩) (e : ∀ a, T.obj (a, 0) = 𝔓.mark Q ⊤ a ⊓ whole X E) (n : ℕ) :
    ∀ᶠ o : ℤ in atTop, ∀ D ∈ Y.ball n, IsExact (𝔓.space Q.sample).axis (T.shift o).obj .unit D := by
  obtain ⟨m, eq⟩ : ∃ m, m = n + (card σ + 1) := ⟨_, rfl⟩
  obtain ⟨w, mem, big⟩ := ((Space.eventually_mem Y 𝔓 m).and (eventually_gt_atTop m)).exists
  obtain ⟨r, model⟩ := (𝔓.eventually_model Y w).exists
  filter_upwards [eventually_gt_atTop (r : ℤ)] with o high D ball
  let U : Region X := ⟨.univ, Set.not_countable_univ, Eq⟩
  let L (t : ℚ) := 𝔓.mark Q ⊤ (o + t • 1) ⊓ whole X E
  have e t : (T.shift o).obj (t • .unit) = L t := .trans (congrArg T.obj (by bundles)) (e _)
  choose κ fin x nodes using fun t : ℚ => h (o + t • 1)
  choose u lies same interp using fun t => 𝔓.interpolate (nodes t) ⊤
  have ring t k : u t k ∈ U.ring E := ⟨(lies t k).2.mono le_top, fun _ _ => congrArg _⟩
  have span t : L t ≤ .span _ (.range (u t)) := fun v i => (range_comb _).le ⟨fun k => .mk _ (i.2 (x t k)), funext fun y => (comb_apply ..).trans (same t v i.1 y).symm⟩
  obtain ⟨N⟩ := model (U := U) (P := Q.sample) (L := L) ⟨⟨le_top, congrArg _⟩, fun t => (span t).trans (Submodule.span_mono (Set.range_subset_iff.2 fun k =>
      ⟨(lies t k).1, ring t k, .of_forall fun s => ⟨_, fin (t + s), (Q.sample.pt <| x _ ·), u _, fun j => .mk _ ((lies t k).1.2 (x _ j)), fun j =>
        ⟨⟨_, le_top, Q.sample.depends _⟩, (lies _ j).1, ring _ j, (ring t k).1.apply _⟩, fun f F => interp _ U s f le_top F _ (mem_cast (𝔓.mark Q ⊤) (lies t k).1.1 (by module))⟩⟩)),
    fun t => ⟨_, Set.finite_range _, Set.range_subset_iff.2 (ring t), span t⟩, ⟨And.left, fun m a v => by simp only [← e, add_smul]; exact (T.shift o).stable.mem m _ v⟩, fun k l =>
      .trans (koszulHomologySize_congr _ fun _ _ => by simp only [L]; congr 2; module) (𝔓.exact_whole h (a := o + (k : ℚ) • 1) fun _ => by simp; norm_cast; grind)⟩
  have agree D (i : D ∈ Y.ball m) : (T.shift o).obj D = N.obj D := by
    refine le_antisymm (fun v k => mem (S := 𝔓.space Q.sample) (K := N.obj) ⟨N.stable, N.exact⟩ D i v fun f s => ?_) (N.least (K := (T.shift o).obj) (T.shift o).stable (fun k => ?_) D)
    · have eq := N.agree (m + 1 : ℕ) (by rw [Nat.abs_cast]; omega)
      rw [← e, Int.cast_smul_eq_zsmul, natCast_zsmul] at eq
      rw [eq]; exact mem_cast (T.shift o).obj ((T.shift o).stable.mem s D v k) (add_sub_cancel ..)
    · rw [← e, Int.cast_smul_eq_zsmul]
  exact .trans (koszulHomologySize_congr _ fun j l => agree _ (ball_mono (Locus.ball_add ball (nsmul_unit_mem j)) (by rw [Fintype.card_fin] at l; norm_cast; omega))) (N.exact D (ball_le ball (by omega)))

end Infinite

section
open MvPolynomial hiding funext funext_iff
variable {X : Factor}

theorem exists_algebraic (ne : (Hodge.locus X.blocks).Nonempty) : ∃ (y : X.Var → Qbar) (j : _), y j ≠ 0 ∧ ∀ f ∈ X.eqs, aeval y f = 0 := by
  obtain ⟨x, j, n, m⟩ : ∃ (x : X.Var → ℂ) (j : _), x j ≠ 0 ∧ ∀ f ∈ X.eqs, aeval x f = 0 := let ⟨x, m⟩ := ne; ⟨(x ⟨(), ·⟩), ((mem_locus.1 m).1 ()).imp fun _ n => ⟨n, (mem_locus.1 m).2 ()⟩⟩
  by_contra! h
  suffices .X j ∈ RingHom.ker (aeval (R := Qbar) x) from n (by simpa using this)
  rw [← (RingHom.ker_isPrime _).radical, ← vanishingIdeal_zeroLocus_eq_radical (K := Qbar)]
  refine fun y z => (aeval_X y j).trans (by_contra fun n => ?_)
  obtain ⟨f, i, n⟩ := h y j n
  exact n ((aeval_map_algebraMap Qbar y f).symm.trans (z _ ((aeval_map_algebraMap Qbar x f).trans (m f i))))

theorem exists_direction (d : 0 < X.d) {y : X.Var → Qbar} {j} (n : y j ≠ 0) (zero : ∀ f ∈ X.eqs, aeval y f = 0) :
    ∃ v : X.Var → Qbar, v ≠ 0 ∧ v j = 0 ∧ ∀ f ∈ X.eqs, ∑ j, aeval y (pderiv j f) * v j = 0 := by
  have cast (f : MvPolynomial X.Var ℤ) : aeval y (f.map (Int.castRingHom ℚ)) = aeval y f := by rw [← algebraMap_int_eq, aeval_map_algebraMap]
  obtain ⟨f, mem, -, near⟩ := X.smooth.jacobian y (ne_iff.2 ⟨j, n⟩) (Set.forall_mem_image.2 fun f i => (cast f).trans (zero f i))
  obtain ⟨v, ker, ne⟩ := (Submodule.ne_bot_iff _).1 <|
    LinearMap.ker_ne_bot_of_finrank_lt (f := (LinearMap.proj j).prod (Matrix.of fun i j => aeval y (pderiv j (f i))).mulVecLin) (by simp; omega)
  have ideal g (m : g ∈ Ideal.span (.range f)) : aeval y g = 0 ∧ ∑ j, aeval y (pderiv j g) * v j = 0 := by
    induction m using Submodule.span_induction with
    | mem _ m => obtain ⟨i, rfl⟩ := m; exact ⟨(mem i).elim fun g ⟨m, e⟩ => e ▸ (cast g).trans (zero g m), congr(($ker).2 i)⟩
    | zero => simp
    | add _ _ _ _ p q => simp [p, q, add_mul, sum_add_distrib]
    | smul _ _ _ p => simp [p, mul_assoc, ← mul_sum]
  refine ⟨v, ne, congr(($ker).1), fun g i => ?_⟩
  obtain ⟨u, n, m⟩ := near _ ⟨g, i, rfl⟩
  simpa [zero g i, cast, pderiv_map, mul_assoc, ← mul_sum, n] using (ideal _ m).2

theorem exists_ratio (d : 0 < X.d) (ne : (Hodge.locus X.blocks).Nonempty) : ∃ j k, ∀ p : Polynomial ℂ, (∀ x ∈ Hodge.locus X.blocks, x j ≠ 0 → p.eval (x k / x j) = 0) → p = 0 := by
  obtain ⟨y, j, n, zero⟩ := exists_algebraic ne
  obtain ⟨v, ne, z, tangent⟩ := exists_direction d n zero
  obtain ⟨k, ne⟩ := ne_iff.1 ne
  have up (f : MvPolynomial X.Var ℤ) : aeval (fun j => algebraMap Qbar ℂ (y j)) f = algebraMap Qbar ℂ (aeval y f) := aeval_algebraMap_apply ℂ y f
  obtain ⟨m, t⟩ := (Hodge.mem_tangent (S := X.blocks) (x := fun s => algebraMap Qbar ℂ (y s.2)) (v := fun s => algebraMap Qbar ℂ (v s.2))).2
    ⟨fun _ => ⟨j, by simpa⟩, fun _ g i => ⟨(up g).trans (by rw [zero g i, map_zero]), .trans (by rw [map_sum]; exact sum_congr rfl fun _ _ => by rw [map_mul, ← up])
      ((congrArg (algebraMap Qbar ℂ) (tangent g i)).trans (map_zero _))⟩⟩
  obtain ⟨c, start, der, near⟩ := exists_curve m t
  have unit : c 0 ⟨(), j⟩ ≠ 0 := by simpa [start]
  have der := hasDerivAt_pi.1 der
  refine ⟨⟨(), j⟩, ⟨(), k⟩, fun p h => by_contra fun p0 => ?_⟩
  have lim := ((der ⟨(), k⟩).div (der ⟨(), j⟩) unit).tendsto_nhdsNE (by simpa [start, z, n] using ne)
  obtain ⟨s, ⟨m, n⟩, k⟩ := (((near.and ((der ⟨(), j⟩).continuousAt.eventually_ne unit)).filter_mono nhdsWithin_le_nhds).and
    (lim.eventually_mem (nhdsNE_le_cofinite _ (p.finite_setOfPred_isRoot p0).compl_mem_cofinite))).exists
  exact k (h _ m n)

theorem le_finrank_sections (d : 0 < X.d) (ne : (Hodge.locus X.blocks).Nonempty) (n : ℕ) : n ≤ Module.finrank Qbar (X.blocks.sections fun _ => n) := by
  obtain ⟨j, k, h⟩ := exists_ratio d ne
  let m (a : Fin n) : X.blocks.Poly Qbar := .X k ^ a.1 * .X j ^ (n - a)
  have mem a : m a ∈ X.blocks.forms Qbar fun _ => n := by
    convert ((isWeightedHomogeneous_X Qbar _ k).pow a.1).mul ((isWeightedHomogeneous_X Qbar (fun s : X.blocks.Var => Pi.single (M := fun _ => ℤ) s.1 1) j).pow (n - a)) using 0
    rw [mem_weightedHomogeneousSubmodule]; congr!; simp
  have : Module.Finite Qbar (X.blocks.sections fun _ => n) := Module.Finite.iff_fg.2 ((X.blocks.var Qbar).fg_deg _)
  suffices LinearIndependent Qbar fun a => (⟨_, _, mem a, rfl⟩ : X.blocks.sections fun _ => n) by simpa using this.fintype_card_le_finrank
  refine Fintype.linearIndependent_iff.2 fun c z a => ?_
  have z : X.blocks.reduce (∑ a, c a • m a) = 0 := by simpa using congrArg Subtype.val z
  have z := X.blocks.locus.reduce_eq_zero.1 (complexify_eq_zero (Ideal.Quotient.eq_zero_iff_mem.1 z))
  simpa [Polynomial.coeff_monomial, Fin.val_inj] using congr($(h (∑ a, .monomial a.1 (algebraMap Qbar ℂ (c a))) fun x i e => (mul_eq_zero_iff_right (pow_ne_zero n e)).1 (by
    rw [← z x i, Polynomial.eval_finsetSum, sum_mul, map_sum, map_sum]; congr! 1 with a
    simp [m, smul_eq_C_mul, pow_sub₀ _ e a.2.le]; ring)).coeff a)

variable (γ) in
theorem le_dim_empty (d : X.d = 1) (ne : (Hodge.locus X.blocks).Nonempty) (k : ℕ) : k ≤ γ.dim (∅ : Problem X.blocks F Unit) fun _ => k :=
  ge_of_tendsto' (γ.tendsto_dim_lift Set.finite_empty _) fun i => (le_div_iff₀ (γ.vol_pos ..)).2 <| by
    have e : (fun j => ⌈(k : ℝ) * (X.blocks.units (γ.n i) j : ℕ)⌉) = fun _ => ((k * γ.n i : ℕ) : ℤ) := funext fun _ => by rw [← Nat.cast_mul, Int.ceil_natCast]; rfl
    rw [Problem.map, Set.image_empty, Problem.size, Problem.rdim_sol_empty_eq_card_mul, e]
    simpa [Blocks.vol, Blocks.units, d] using (Nat.cast_le (α := ℝ)).2 (le_finrank_sections (by omega) ne (k * γ.n i))

end

section
open Polynomial
variable {p q : ℝ[X]}

theorem coeff_nonneg {n} (l : p.natDegree ≤ n) (h : ∀ k : ℕ, 0 ≤ p.eval (k : ℝ)) : 0 ≤ p.coeff n := le_of_not_gt fun lt => by
  obtain rfl := l.antisymm (le_natDegree_of_ne_zero lt.ne)
  obtain z | z := p.natDegree.eq_zero_or_pos
  · exact lt.not_ge (by simpa [z, coeff_zero_eq_eval_zero] using h 0)
  exact (((p.tendsto_atBot_of_leadingCoeff_nonpos (natDegree_pos_iff_degree_pos.1 z) lt.le).comp tendsto_natCast_atTop_atTop).eventually_lt_atBot 0).exists.elim fun k => (h k).not_gt

theorem linear_of_bounds {ε a b : ℝ} (h : ∀ k : ℕ, p.eval (k : ℝ) ∈ Set.Icc (ε * k) (a * k + b)) : ∃ c ≥ ε, p.derivative = C c := by
  have low {n} (l : p.natDegree ≤ n) (k : 1 ≤ n) := coeff_nonneg (natDegree_sub_le_of_le l ((natDegree_monomial_le ε).trans k) |>.trans (max_self n).le) fun k => by simpa using (h k).1
  have deg : p.natDegree ≤ 1 := le_of_not_gt fun lt => by
    have x := low le_rfl lt.le
    have y := coeff_nonneg (natDegree_sub_le_of_le ((natDegree_linear_le (a := a) (b := b)).trans lt.le) le_rfl |>.trans (max_self _).le) fun k => by simpa using (h k).2
    simp [coeff_monomial, coeff_X, coeff_C, lt.ne, lt.ne_zero] at x y
    exact ne_zero_of_natDegree_gt lt (leadingCoeff_eq_zero.1 (y.antisymm x))
  exact ⟨p.coeff 1, by simpa using low deg le_rfl, by nth_rw 1 [eq_X_add_C_of_natDegree_le_one deg]; simp⟩

end

open Hodge in
theorem exists_slope {S : Blocks} [Nonempty S.ι] {v ρ} (h : S.locus.IsVolume v ρ) {f} (s : Hodge.Smooth f) (i) : ∃ p : Polynomial ℝ,
    p.coeff 1 = (current h (res (fn f) * fubini i)).re ∧ ∀ t : ℚ, |t| ≤ 1 → p.eval (t : ℝ) = h.measure (Pi.single i t, 0) (f · |>.re) := by
  let u (x : AmbientAffineSpace S) := Real.log (∑ j, ‖x ⟨i, j⟩‖ ^ 2) / 2
  refine ⟨∑ k ∈ range (Module.finrank ℂ (Ext (AmbientAffineSpace S)) + 2), .monomial k ((k.factorial : ℝ)⁻¹ * (current h (res (fn f * theta u ^ k))).re), by simp [Polynomial.coeff_monomial]; rfl, fun t l =>
    .trans ?_ (congrArg Complex.re (current_eq h (D := (Pi.single i t, 0)) s (.const 0) (degree_mem_ball fun k => by by_cases k = i <;> simp [*])))⟩
  rw [show pot (Pi.single i t, 0) = (t : ℝ) • u by rw [pot, Fintype.sum_eq_single i (by simp +contextual)]; simp [u],
    nilpotentExp_eq (pow_eq_zero_of_le (Nat.le_add_right _ 2) theta_pow), theta_smul, Polynomial.eval_finsetSum]
  simp only [mul_sum, map_sum, Complex.re_sum, _root_.smul_pow, mul_smul_comm, map_smul, smul_eq_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_pow,
    Complex.re_ofReal_mul, Polynomial.eval_monomial]
  congr! 1; ring

namespace Infinite
open Sheaf
variable (𝔓 : Infinite τ γ E)

variable {𝔓} in
theorem measure_shift {H : 𝔓.Host Y} {T : Sheaf H} {a' b b' : ι → ℚ} {ρ ρ' g} (h : Y.IsVolume (volume (T.shift a).mod) ρ) (k : Y.IsVolume (volume (T.shift a').mod) ρ')
    (m : (b, 0) ∈ Y.ball 1) (m' : (b', 0) ∈ Y.ball 1) (e : b + a = b' + a') (s : Y.Smooth g) (l : ∀ v : Y.sphere, 0 ≤ g v) : h.measure (b, 0) g = k.measure (b', 0) g :=
  tendsto_nhds_unique_of_eventuallyEq (h.tendsto (ball_inner m) s) (k.tendsto (ball_inner m') s) <| (eventually_div (Smooth.mem (D := (0, g)) s) one_pos).mono fun q i => by
    have l {b} := below_add (degree_mem b) ⟨_, i⟩ fun v => (div_mem q ⟨l v, le_rfl⟩).1
    rw [Locus.slope, Locus.slope, fwdDiff, fwdDiff, Sheaf.volume_sub _ l, Sheaf.volume_sub _ l]; simp only [shift_obj, Prod.mk_add_mk, add_zero, e]

variable [Theta.Multipliers R] [IsHard (lin R)] [AlgClosed R] [IsHard (lin F)] [AlgClosed F] [γ.HasSections]

theorem exists_free {S : Blocks} [Nonempty S.ι] [Fact (∀ i, S.moving i)] (Z : RamanujanBound.Variety Qbar) [Embedded Z S] : ∃ (H : 𝔓.Host S.locus) (T : Sheaf H), ∀ᶠ o : ℤ in atTop,
    letI M (k : ℕ) := (T.shift (o + k : ℤ)).mod
    ∃ (h : ∀ k, S.locus.IsVolume (volume (M k)) (Locus.rank (M k))) (b : Fin (card S.Var + 1) → ℝ), ∑ j, b j = 1 ∧ (1, ∑ j, b j • current (h j)) ∈ 𝔓.has Z ∧
      ∀ k, Locus.rank (M k) 0 = γ.dim (∅ : Problem S F Unit) fun _ => o + k := by
  obtain ⟨cycle, one⟩ := γ.cl_empty (S := S) Z
  let Q := grid τ S
  let u : Link (𝔓.host Unit Q) ⟨𝔓.space Q.sample⟩ := ⟨.proj (), fun _ _ e => funext fun _ => e, fun _ _ => rfl, fun _ _ => rfl⟩
  let T := (𝔓.sheaf Q ∅).map u
  have obj a : T.obj (a, 0) = 𝔓.mark Q ⊤ a ⊓ whole _ E := le_antisymm (Submodule.map_le_iff_le_comap.2 fun _ m => ((mem_sheaf.1 m).1 ()).imp_right (integral_degree.le ·))
    fun v m => ⟨fun _ => v, mem_sheaf.2 ⟨fun _ => ⟨m.1, integral_degree.ge m.2⟩, nofun⟩, rfl⟩
  refine ⟨_, T, ?_⟩
  filter_upwards [eventually_forall_ge_atTop.2 (𝔓.eventually_free Grid.Fits.sees T obj (radius S.Var (card S.Var) + (𝔓.test S.locus).n)),
    eventually_forall_ge_atTop.2 (𝔓.eventually_good cycle ((𝔓.test S.locus).n + 1)), eventually_gt_atTop 0] with o exact good pos
  have exact (k : ℕ) := exact (o + k) (by simp)
  have h (k : ℕ) := (T.shift (o + k : ℤ)).isLattice.isVolume (Graded.Mod.regular_iff.2 fun D m => (Space.Stable.koszulHomologySize_mod ..).trans (exact k D (ball_le m le_self_add)))
  have rank a b : Locus.rank (T.shift a).mod b = (T.shift a).rank b := congrArg ENNReal.toReal (Rk.top_bot_subtype _)
  have reads (k : ℕ) i : 𝔓.reads i (𝔓.sheaf Q (∅ : Problem S F Unit)) (o + k : ℤ) = read (volume (T.shift (o + k : ℤ)).mod) (Locus.rank (T.shift (o + k : ℤ)).mod) i := by
    have good := good (o + k) (by simp) Q
    rw [← (𝔓.adds_reads i).hom (u.hom (T := T) fun _ _ => Submodule.mem_map_of_mem) u.injective good (fun b l => (defect_map u).trans (good b l)) fun _ _ => Sheaf.rank_map u]
    refine .trans (by rw [zero_add]) (((𝔓.adds_reads i).shift T 0 (o + k : ℤ)).symm.trans ?_)
    obtain p | t := i
    · exact mean_eq p fun D m => exact k D (ball_le m le_add_self)
    · rw [reads, Sum.elim_inr, zero_add]; exact (rank ..).symm
  obtain ⟨b, -, e⟩ := exists_lagrange (card S.Var) o
  have value {f x} (h : Value f x) r := h.unique (Value.sum (fun j => ⟨b j, rfl, .of_forall fun _ => rfl⟩) univ fun j => f (o + j)) (eventually_atTop.2 ⟨o, e f r⟩)
  refine ⟨h, fun j => (b j).eval 0, by simpa using (value ⟨1, rfl, .of_forall fun _ => rfl⟩ (isEventuallyPolynomial_eval (p := 1) (by simp))).symm, ?_, fun k => ?_⟩
  · have mem := (volumes S).sum_smul_mem (t := univ) (fun j => (b j).eval 0) fun j _ => Submodule.subset_span ⟨_, _, h j, rfl⟩
    simp only [Prod.smul_mk, ← prod_mk_sum] at mem
    refine (congrArg (fun x => (x, _) ∈ volumes S) (funext fun i => ?_)).mpr mem
    change 𝔓.reading Z 1 i = _
    rw [← one, value (𝔓.value_reads_sheaf_reading Z Q cycle i) (by simpa using (𝔓.adds_reads i).recurs (a := 0) (o := o) unimodular_axes (by simpa using good o le_rfl Q)), Finset.sum_apply]
    exact sum_congr rfl fun j _ => by rw [reads, mul_comm]; rfl
  rw [rank, adds_rank.shift, Sheaf.rank_map, 𝔓.rank_sheaf _ _ (by simp; positivity)]; simp

open Polynomial GaussianVarieties.Weil in
theorem positive {X : Factor} [Fact (∀ i, (obj X).S.moving i)] {f} (d : X.d = 1) (ne : (Hodge.locus X.blocks).Nonempty) (s : Hodge.Smooth f) (pos : ∀ x ∈ Hodge.locus X.blocks, 0 < (f x).re) :
    ∃ t ∈ 𝔓.has (S := (obj X).S) (obj X).var, t.2 (Hodge.res (Hodge.fn f) * Hodge.fubini ()) ≠ 0 := by
  obtain ⟨⟨H, T, free⟩, a, zero⟩ := 𝔓.exists_free (S := X.blocks) (obj X).var, eventually_atTop.1 (γ.cl_empty (S := X.blocks) (obj X).var).1
  obtain ⟨o, ⟨h, b, one, has, rank⟩, big⟩ := ((tendsto_natCast_atTop_atTop.eventually free).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop (a ()))).exists
  choose p coeff eval using fun k => exists_slope (h k) s ()
  have g := s.re.locus
  have eq (k : ℕ) : p k = taylor (k : ℝ) (p 0) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, add_comm (k : ℝ), ← taylor_taylor, ← ih]
      refine eq_of_infinite_eval_eq _ _ (((Set.Icc_infinite (neg_one_lt_zero (R := ℚ))).image Rat.cast_injective.injOn).mono (Set.image_subset_iff.2 fun t m => ?_))
      have l : |t| ≤ 1 ∧ |t + 1| ≤ 1 := by constructor <;> exact abs_le.2 ⟨by linarith only [m.1], by linarith only [m.2]⟩
      rw [Set.mem_preimage, Set.mem_ofPred, eval _ t l.1, taylor_eval, ← Rat.cast_one, ← Rat.cast_add, eval k _ l.2]
      exact measure_shift (T := T) (b := Pi.single () t) (b' := Pi.single () (t + 1)) (h (k + 1)) (h k) (degree_mem_ball (by simpa using l.1)) (degree_mem_ball (by simpa using l.2))
        (by ext; simp; ring) g fun v => (pos v v.2.1).le
  obtain ⟨ε, ε0, low⟩ := isCompact_univ.exists_forall_le' (fun v _ => ((g.diff v).continuousAt.comp continuousAt_subtype_val).continuousWithinAt) fun (v : X.blocks.locus.sphere) _ => pos v v.2.1
  obtain ⟨C, high⟩ := exists_abs_le (Smooth.mem (D := (0, _)) g)
  obtain ⟨u, v, dim⟩ : ∃ u v, ∀ k : ℕ, γ.dim (∅ : Problem X.blocks F Unit) (fun _ => o + k) = u + (o + k) * v := ⟨_, _, fun k =>
    (Germs.dim_eq_chi (X := (obj X).var) fun b l => zero b fun i => (le_add_of_le_of_nonneg big k.cast_nonneg).trans (l i)).trans (by
      simp [Λ.line, Blocks.dim, d, sum_range_succ, add_mul (1 : Λ (obj X).var γ)]; rfl)⟩
  obtain ⟨c, l, der⟩ := linear_of_bounds (p := p 0) (ε := ε) (a := C * v) (b := C * (u + o * v)) fun k => by
    have m : (0, 0) ∈ X.blocks.locus.ball (inner X.blocks.Var) := ball_inner (degree_mem_ball (by simp))
    have x := (h k).measure_mono m (.const ε) g (low · trivial)
    have y := (h k).measure_mono m g (.const C) fun v => le_of_abs_le (high v)
    simp only [(h k).measure_const m, rank, Int.cast_natCast] at x y
    rw [show (p 0).eval (k : ℝ) = (h k).measure (0, 0) (f · |>.re) by simpa only [eq k, taylor_eval, Rat.cast_zero, zero_add, Pi.single_zero] using eval k 0 (by simp)]
    exact ⟨le_trans (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left o.cast_nonneg).trans (by simpa using le_dim_empty γ d ne (o + k))) ε0.le) x, y.trans_eq (by rw [dim]; ring)⟩
  have slope k := (coeff k).symm.trans (show _ = c by rw [eq k, taylor_coeff_one, der, eval_C])
  refine ⟨_, has, fun z => (ε0.trans_le l).ne' ?_⟩
  simpa only [LinearMap.sum_apply, LinearMap.smul_apply, Complex.re_sum, Complex.smul_re, slope, ← sum_smul, one, one_smul, Complex.zero_re] using congrArg Complex.re z

end Infinite
end Arakelov.Current
