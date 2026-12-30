import Gln.GaussianModel.ArthurParameters.Ramified.ConeClass
import Gln.GaussianModel.ArthurParameters.Ramified.LatticeHodgeClass
import Gln.GaussianModel.ArthurParameters.Chow.FormalChart

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Ramified
open Matrix Cartan Word Chevalley Ground RamanujanBound _root_.ArthurParameters.Carrier
variable {ι n : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} {G : Chevalley C n} {𝔊 : Ground}

section
variable {w : List C.Node} {𝔖 : Setup G 𝔊 w} [𝔖.Wide] {E : Embedding 𝔖} {M : E.Moduli}

theorem eqOn_chart (S : Side G 𝔊 w) (γ t t') : Set.EqOn (M.chart S γ t).pt (M.chart S γ t').pt (S.F.cone.B.zeros S.F.cone.core) :=
  (Chow.isMap_chart _).eqOn (Chow.isMap_chart _) fun y m c => by
    obtain ⟨x, rfl⟩ := y.exists_coords c
    obtain ⟨l, rfl⟩ := S.F.model.coords_surjective x
    exact (M.chart_pt t ((S.point (S.F.mem_core.1 m)).lies 𝔖 γ)).trans (M.chart_pt t' ((S.point (S.F.mem_core.1 m)).lies 𝔖 γ)).symm

theorem exists_chart (S : Side G 𝔊 w) (γ) (t u t' : M.X.G →+ ℤ) (b : n) : ∃ φ : Cut.Chart M.X S.F.cone, Set.EqOn φ.pt (M.chart S γ t').pt (S.F.cone.B.zeros S.F.cone.core) ∧
    (∀ g l, φ.deg g l = (M.chart S γ t).deg g l + u g * ((if l < S.F.len then S.F.q else 1 : ℤ) * (G.hodge S.word 𝔊.k S.word.length b).1 l)) ∧
      ∀ {g a k}, a ∈ M.X.deg g → (M.chart S γ t).Vanishes k a → ∀ c, φ.Vanishes k (a * c) := by
  obtain ⟨φ, deg, val⟩ := exists_twist (M.twisted S γ t) ⟨_, minor S.F b le_rfl (G.top _ _), (S.F.scaling.part_le _ (minor_mem S.F b le_rfl _) :)⟩ u fun v =>
    isUnit_of_dvd_unit (map_dvd _ ((Finset.dvd_prod_of_mem (minor S.F · le_rfl (G.top _ _)) (Finset.mem_univ b)).trans (wedge_eq S.F ..).symm.dvd)) (Side.isUnit_θ v)
  refine ⟨φ.chart, (Chow.isMap_chart _).eqOn (Chow.isMap_chart _) fun y m c => ?_, fun g => congrFun (φ.deg_chart ▸ (M.twisted S γ t).deg_chart ▸ deg g :
    φ.chart.deg g = (M.twisted S γ t).chart.deg g + _), fun {g a k} m z c => ?_⟩
  · obtain ⟨x, rfl⟩ := y.exists_coords c
    obtain ⟨l, rfl⟩ := S.F.model.coords_surjective x
    have last := S.F.mem_core.1 m
    obtain ⟨v, e⟩ : ∃ v : S.F.cone.Near 𝔊.k, v.eval = S.coords l :=
      ⟨S.near l fun _ f => ⟨1, (pow_one _).trans (((S.point last).family 𝔖 γ).le_ker (.id _ _) ((S.point last).core f))⟩, rfl⟩
    obtain ⟨χ, k⟩ := val v
    refine (φ.pt_chart (S.F.model.coords l) v e).trans <| .trans ?_ <| ((M.twisted S γ t).pt_chart (S.F.model.coords l) v e).symm.trans <|
      eqOn_chart S γ t t' m
    exact Variety.Coords.pt_eq_iff.2 ⟨χ, fun _ a m => congr($k a).trans (Variety.scale_apply _ _ m)⟩
  suffices S.F.cone.B.Approx (φ.chart.ring (a * c)) k 1 0 from (one_smul ..).symm.trans (this.trans (LinearMap.map_zero _))
  replace z : S.F.cone.B.Approx ((M.twisted S γ t).chart.ring a) k 1 0 := (one_smul ..).trans (z.trans (LinearMap.map_zero _).symm)
  refine φ.approx_chart.2 fun R _ _ v h => ?_
  have := (M.twisted S γ t).approx_chart.1 z R v h
  rw [map_one, one_mul, map_zero] at this ⊢
  rw [map_mul, (val v).choose_spec, Variety.scale_apply _ _ m, this]; simp

variable {S : Bool → Side G 𝔊 w} (A : M.Atlas S) (b : n) (r : ℕ)

structure TrivializedClassPair where
  L : Bool → M.X.G
  generated (i) : M.X.Generated (L i)
  φ (i) : 𝔖.Site → Cut.Chart M.X (S i).F.cone
  same (i c) : Set.EqOn (φ i c).pt (M.chart (S i) c.γ (A.t i)).pt ((S i).F.cone.B.zeros (S i).F.cone.core)
  a : Bool → ℕ
  a_pos (i) : 0 < a i
  near (i c) : (φ i c).deg (L i) = 0
  far (i c) : (φ i c).deg (L !i) = a i • (cone (S i).F b r).lam
  s : ℝ
  s_pos : 0 < s
  seshadri (i) (x : M.X.Point) : (∃ y ∈ M.cover.Z, x ≤ y) → (∀ c : 𝔖.Site, x ∉ (M.chart (S i) c.γ (A.t i)).core) →
    ∃ b n : ℕ, 0 < b ∧ s * b ≤ n ∧ ∃ f ∈ M.X.deg (b • L i), f ∉ x.ideal ∧ ∀ c, (φ i c).Vanishes n f

def withPt {k : Type} [Field k] {X : Variety k} {T : Cut.Cone k} {φ ψ : Cut.Chart X T} (e : Set.EqOn φ.pt ψ.pt (T.B.zeros T.core)) : Cut.Chart X T :=
  { φ with pt := ψ.pt, mem_pt m := e m ▸ φ.mem_pt m, injOn := ψ.injOn, immersion u v m := e m ▸ φ.immersion u v m }

def recast {k : Type} [Field k] {X : Variety k} {T : Cut.Cone k} (l s free) (φ : Cut.Chart X T) : Cut.Chart X { T with lam := l, spread := s, free := free } :=
  ⟨φ.deg, φ.ring, φ.map_mem, φ.pt, φ.mem_pt, φ.injOn, @Cut.Chart.immersion _ _ _ _ φ, φ.dim_eq⟩

theorem core_recast {k : Type} [Field k] {X : Variety k} {T : Cut.Cone k} (l s free) {φ ψ : Cut.Chart X T} (e : Set.EqOn φ.pt ψ.pt (T.B.zeros T.core)) :
    (recast l s free (withPt e)).core = ψ.core := rfl

variable {A b r}

def TrivializedClassPair.chart (B : TrivializedClassPair A b r) (i) (c : 𝔖.Site) : Cut.Chart M.X (cone (S i).F b r) := recast (T := (S i).F.cone) _ _ (cone (S i).F b r).free (withPt (B.same i c))

theorem TrivializedClassPair.core (B : TrivializedClassPair A b r) (i c) : (B.chart i c).core = (A.carrier.chart (i := i) c).core := core_recast ..

def TrivializedClassPair.carrier (B : TrivializedClassPair A b r) : Cut.Carrier M.cover fun i => cone (S i).F b r where
  __ := B
  Site _ := 𝔖.Site
  chart := B.chart _
  near := B.near _
  far := B.far _
  disjoint := by simp only [B.core]; exact A.carrier.disjoint
  core_subset {i} := by simp only [B.core]; exact A.carrier.core_subset (i := i)
  sheet c := M.sheetAt c.γ
  move_sheet {i} := by simp only [B.core]; exact A.carrier.move_sheet (i := i)
  star {i} := by simp only [B.core]; exact A.carrier.star (i := i)
  pair {i j} := by simp only [B.core]; exact A.carrier.pair (i := i) (j := j)
  seshadri := by simp only [B.core]; exact B.seshadri

end

set_option maxHeartbeats 800000 in
theorem exists_weight_bound₂ (rank : ∀ i, ∃ j ≠ i, C.A i j ≠ 0) {D : List C.Node} (all : ∀ s, s ∈ D) (ne : D ≠ []) {ξ} (h : G.Contracts ξ) (b : n) (r p : ℕ) :
    ∃ K Q : ℕ, ∀ R, ∃ r₀, ∀ (𝔊 : Ground) [RamanujanBound.Formal.IsLocallyFinite 𝔊.k 𝔊.p], 𝔊.p = p → Q ≤ 𝔊.q → r₀ ≤ 𝔊.r →
      ∃ (𝔖 : Setup G 𝔊 (D ++ D.reverse)) (_ : 𝔖.Wide) (E : Embedding 𝔖) (M : E.Moduli) (A : M.Atlas (sides 𝔊 D h)) (B : TrivializedClassPair A b r),
        R ≤ 𝔖.radius ∧ M.cover₂.Lefschetz ∧ ∀ i, B.a i / B.s ≤ 2 * K * (bif i then 1 else 𝔊.q : ℕ) := by
  have len := List.length_pos_iff.2 ne
  obtain ⟨K, Q, systems⟩ := exists_systems (G := G) (w := D ++ D.reverse) rank (fun s => List.mem_append_left _ (all s)) (by simp; omega) b p
  refine ⟨K, Q, fun R => (Filter.eventually_atTop.1 (systems R)).imp fun r₀ systems 𝔊 _ e large deep => ?_⟩
  obtain ⟨𝔖, _, E, M, e, c, N, roomy, lef, pos, le, hodge, single⟩ := systems _ deep 𝔊 e large rfl
  let J (i) : Fin ((D ++ D.reverse).length + 1) := ⟨(sides 𝔊 D h i).front.length, by cases i <;> simp [sides]⟩
  obtain ⟨A, -⟩ := M.exists_atlas ne h fun i => ⟨_, c, N, pos, le, hodge (J i)⟩
  have q := 𝔊.F₀.one_lt_q
  have : 0 < K := Nat.pos_of_mul_pos_right (pos.trans_le le)
  obtain ⟨inv, back⟩ : ∃ e : M.X.G →+ E.τ → ℤ, ∀ g, e (M.map.deg g) = g :=
    ⟨(AddEquiv.ofBijective _ M.bijective).symm.toAddMonoidHom, (AddEquiv.ofBijective _ M.bijective).symm_apply_apply⟩
  let g (j) := M.map.deg (Pi.single (e j) 1 : E.τ → ℤ)
  have free (j) : M.X.Generated (g j) := fun x =>
    have ⟨a, m, no⟩ := Variety.generated_spaces 𝔊.k _ (g := Pi.single (e j) 1) (fun _ => by rw [Pi.single_apply]; positivity) (M.map.pt x)
    ⟨_, M.map.map_mem m, mt (M.map.mem_pt m).2 no⟩
  let L (i) := 𝔊.q • g (.inl (J i)) + (𝔊.q * r) • g (.inr (J i))
  let t (i) : M.X.G →+ ℤ := (∑ j, (2 * c * bif j && !i then 𝔊.q else 1) • Pi.evalAddMonoidHom (fun _ => ℤ) (e (.inl (J j)))).comp inv
  choose φ same twist vanishes using fun i (d : 𝔖.Site) => exists_chart (sides 𝔊 D h i) d.γ (t i) (r • t i) (A.t i) b
  have deg (i j d) : (φ i d).deg (L j) = (if j = i then 0 else 2 * c * (𝔊.q - 1) * bif i then 1 else 𝔊.q) • (cone (sides 𝔊 D h i).F b r).lam := funext fun l => by
    have ht : t i (L j) = 𝔊.q * (2 * c * bif j && !i then 𝔊.q else 1 : ℕ) := by
      simp only [L, map_nsmul, map_add]
      simp only [t, g, AddMonoidHom.comp_apply, back]
      cases i <;> cases j <;> simp [J, sides, ne]
    have node := (sides 𝔊 D h i).getElem_rotate ((sides 𝔊 D h i).rotate.symm l)
    simp only [Equiv.apply_symm_apply] at node
    have θ (b) := (G.hodge_eq (k := 𝔊.k) b le_rfl).2 l l.2
    have lam (b) := (G.hodge_eq (k := 𝔊.k) b (sides 𝔊 D h i).F.len_le).2 l l.2
    simp only [ite_eq_left l.2] at θ
    simp only [← θ, ← mul_ite_zero, mul_right_inj' (two_ne_zero' ℤ)] at lam
    rw [twist, M.chart_deg, AddMonoidHom.smul_apply, ht, map_add, map_nsmul, map_nsmul, M.weight_deg, M.weight_deg, E.weight_single, E.weight_single, Pi.add_apply,
      Pi.smul_apply, Pi.smul_apply, (hodge _).weight, single, ← node]
    change _ + _ * ((if l < (sides 𝔊 D h i).F.len then (sides 𝔊 D h i).F.q else 1 : ℤ) * (∑ b, G.hodge _ 𝔊.k _ b).1 l) + _ =
      (_ : ℕ) • (sides 𝔊 D h i).F.q • ((∑ b, G.hodge _ 𝔊.k _ b).1 l + r • (G.hodge _ 𝔊.k _ b).1 l)
    simp only [Prod.fst_sum, Finset.sum_apply, lam, Fin.getElem_fin, ← θ, ← Finset.mul_sum, Finset.sum_ite_irrel, Finset.sum_const_zero]
    generalize ∑ b, (G.hodge (sides 𝔊 D h i).word 𝔊.k (sides 𝔊 D h i).word.length b).1 l = x
    generalize (G.hodge (sides 𝔊 D h i).word 𝔊.k (sides 𝔊 D h i).word.length b).1 l = y
    have lt : l < D.length + D.length := l.2.trans_eq (by cases i <;> simp [sides, half])
    by_cases k : l < D.length <;> cases i <;> cases j <;>
      simp [J, sides, half, Side.rotate, k, lt, show l - D.length < D.length by omega, show l - D.length < D.length + D.length by omega, Nat.cast_sub q.le] <;> ring
  refine ⟨𝔖, ‹_›, E, M, A, ⟨L, fun i x => add_mem (nsmul_mem (free _ x) _) (nsmul_mem (free _ x) _), φ, same, fun i => 2 * c * (𝔊.q - 1) * bif i then 1 else 𝔊.q,
    fun i => by have := Nat.sub_pos_of_lt q; cases i <;> dsimp only [cond] <;> positivity, by simp [deg], by simp [deg], 𝔊.q * c / K, by positivity,
    fun i x ⟨y, m, l⟩ no => ?_⟩, roomy, lef, fun i => ?_⟩
  · obtain ⟨j, no, z⟩ := M.seshadri (sides 𝔊 D h i) (t i) (hodge (J i)) m l fun d ⟨y, m, e⟩ => no d ⟨y, m, (eqOn_chart _ _ _ _ m).trans e⟩
    obtain ⟨a, k, ne⟩ := nsmul_mem (free (.inr (J i)) x) (𝔊.q * r)
    have mem := M.X.pow_mem (M.map.map_mem (E.form _ j).mem) 𝔊.q
    refine ⟨1, N * 𝔊.q, one_pos, ?_, _ * a, (one_nsmul (L i)).symm ▸ SetLike.mul_mem_graded mem k, x.isPrime.mul_notMem (mt (x.isPrime.mem_of_pow_mem _) no) ne,
      fun d => vanishes i d mem (z _ _) a⟩
    rw [Nat.cast_one, mul_one, div_le_iff₀ (by positivity)]
    norm_cast; grw [le]; exact le_of_eq (by ring)
  · dsimp only
    rw [div_le_iff₀ (by positivity)]
    grw [Nat.sub_le]
    push_cast; field_simp; rfl

end ArthurParameters.Ramified
