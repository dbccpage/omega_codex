import Gln.GaussianModel.AllRanks.Weight.Points.Reduction
import Gln.GaussianModel.AllRanks.Weight.Quotient
import Gln.GaussianModel.MaassForms.RichFields.UltraproductSubfields
import Gln.GaussianModel.QuaternionForms.ValuedFieldLimits.Rescaling.Main

noncomputable section

namespace Grand

open GaussianFoundations GaussianFoundations.Laurent Lin.Sub Filter Topology
open GaussianFoundations.Galois (Point SitedFieldEmbedding)
open QuaternionForms hiding ulim
open Maass (FieldUltraproduct ulim HasLim)

variable {I ι : Type} [Finite ι] {U : Ultrafilter I} {E : I → Type} [∀ i, VField (E i)] {K L : Type} [VField K] [VField L] {a : ∀ i, E i}

theorem hasLim_graph (l : Lies .univ a) : HasLim fun i => (toOp _ (a i)).graph :=
  let ⟨_, _, c, l⟩ := l.exists_countable
  .of_on c fun i => Op.lies_iff.1 ((toOp _).toNHom.lies (Family.lies_apply l i))

theorem hasLim_ran (l : Lies .univ a) : HasLim fun i => ran (a i) :=
  let ⟨_, _, c, l⟩ := l.exists_countable; .of_on c fun i => on_ran (Family.lies_apply l i)

theorem exists_idem_family (X : ∀ i, (lin (E i)).Sub Unit) [HasLim X] :
    ∃ e : ∀ i, E i, Lies .univ e ∧ ∀ i, 0 ≤ v (e i) ∧ e i * e i = e i ∧ ran (e i) = X i := by
  obtain ⟨S, c, o⟩ := HasLim.exists_on X
  exact Family.choice_on c (fun i => exists_int_idem (X i)) fun g f i e ⟨h, j, r⟩ =>
    ⟨by simpa, by rw [← smul_mul', j], by rw [← smul_ran, r, (on_iff_lies.1 (o i)).fixed f]⟩

theorem ulim_ran_eq_range (l : Lies .univ a) {b : Op _} (h : b.graph = ulim U fun i => (toOp _ (a i)).graph) : ulim U (fun i => ran (a i)) = b.range := by
  have := hasLim_graph l
  simp only [← range_toOp, Op.range, h, Maass.ultralimit_map₂]

namespace Pack

variable (U E)

def tights : Subring (∀ i, E i) := ⟨⟨⟨⟨{a | Tight U.1 a}, fun h k => Tight.mul h k⟩, Tight.one⟩,
  fun h k => Tight.add h k, Tight.zero⟩, fun h => Tight.neg h⟩

instance : MulSemiringAction 𝔖 (tights U E) where
  smul g a := ⟨fun i => g • a.1 i, Tight.smul a.2 g⟩
  one_smul _ := Subtype.ext (funext fun _ => one_smul ..)
  mul_smul _ _ _ := Subtype.ext (funext fun _ => mul_smul ..)
  smul_zero _ := Subtype.ext (funext fun _ => smul_zero _)
  smul_add _ _ _ := Subtype.ext (funext fun _ => smul_add ..)
  smul_one _ := Subtype.ext (funext fun _ => smul_one _)
  smul_mul _ _ _ := Subtype.ext (funext fun _ => smul_mul' ..)

theorem exists_ultraOp : ∃ φ : tights U E →ᵣ Op (FieldUltraproduct U fun i => lin (E i)), ∀ a, (φ a).graph = ulim U fun i => (toOp _ (a.1 i)).graph := by
  have (a : tights U E) := hasLim_graph a.2.lies
  have (a : tights U E) : ∃ b : Op _, b.graph = ulim U fun i => (toOp _ (a.1 i)).graph :=
    Op.exists_graph.2 (by rw [← Maass.ultralimit_map₂, ← Maass.ultralimit_comap]; simp)
  choose φ e using this
  refine ⟨⟨.mk' ⟨⟨φ, Op.graph_inj.1 ?_⟩, fun a b => Op.graph_inj.1 ?_⟩ fun a b => Op.graph_inj.1 ?_, fun g a => Op.graph_inj.1 ?_⟩, e⟩
  · simpa [e, Op.graph_one] using (Maass.ultralimit_natural₂ U (K := fun i => lin (E i)) (ι := Unit) (κ := Unit) (fun _ => ⊤) (fun _ => ⊤)
      (fun _ _ => relOfMat (1 : Mat Unit Unit)) (by simp)).2
  · simp only [e, Op.graph_mul, Subring.coe_mul, Pi.mul_apply, map_mul]
    exact (Maass.ultralimit_natural₂ U _ _ relComp (by simp)).2
  · change (φ _).graph = (φ a + φ b).graph
    simp only [e, Op.graph_add, Subring.coe_add, Pi.add_apply, map_add]
    have := (Maass.ultralimit_natural₂ U (fun i => (toOp _ (a.1 i)).graph) (fun i => (toOp _ (b.1 i)).graph)
      (fun X Y => (relOfMat (.fst + .snd : Mat (Unit ⊕ Unit) Unit)).relComp ((X.relProd Y).relComp (relOfMat (.pair 1 1 : Mat Unit _)))) (by simp)).2
    exact this
  · change (φ _).graph = (g • φ a).graph
    rw [Op.graph_smul, e, e, ← Maass.ultralimit_perm]
    simp only [← Op.graph_smul, ← map_smul]; rfl

end Pack

variable (Λ : Lim U E L)

theorem exists_limPoint : ∃ x : Point (FieldUltraproduct U fun i => lin (E i)) (lin L),
    ∀ a, Tight U a → x (ulim U fun i => (toOp _ (a i)).graph) = (toOp L (Λ a)).graph := by
  obtain ⟨φ, e⟩ := Pack.exists_ultraOp U E
  let ψ : Pack.tights U E →ᵣ L := ⟨.mk' ⟨⟨(Λ ·.1), Λ.map_one⟩, fun a b => Λ.map_mul a.2 b.2⟩ fun a b => Λ.map_add a.2 b.2, fun g a => Λ.map_smul g a.1⟩
  refine (Pack.exists_point_of_idem φ ((toOp L).toNHom.comp ψ) (fun κ _ _ _ => ?_) (fun B => ?_) fun a => ?_).imp
    fun x h a t => e ⟨a, t⟩ ▸ h ⟨a, t⟩
  · choose u m s using fun i => ((Pack.hasUnits _).map (𝒪.ofConst (E i)).toRingHom) κ
    obtain ⟨g, -, l⟩ := Family.exists_common u (1 : L)
    refine ⟨fun j k => ⟨_, Tight.int (fun i => g i • u i j k) (l.of fun h q => funext fun i => congrFun₂ (congrFun q i) j k)⟩,
      fun _ j k _ => Subtype.ext (funext fun i => ?_), Subtype.ext (funext fun i => ?_)⟩
    · by_cases h : j = k <;> simp [← smul_mul', ← 𝒪.coe_mul, m, h]
    · simpa [Finset.smul_sum] using congrArg (g i • 𝒪.incl _ ·) (s i)
  · obtain ⟨X, _, rfl⟩ := Maass.exists_ultralimit_eq B
    obtain ⟨p, l, h⟩ := exists_idem_family X
    exact ⟨⟨p, Tight.of_v (s := 0) (fun i => (h i).1) l⟩, Subtype.ext (funext fun i => (h i).2.1), (ulim_ran_eq_range l (e _)).symm.trans (by simp [h])⟩
  · have := hasLim_ran a.2.lies
    rw [← Op.rk_range (x := φ a), ← ulim_ran_eq_range a.2.lies (e a)]
    exact ((toOp L).rank_map _).trans_le <| le_of_forall_lt_imp_le_of_dense fun r l =>
      Maass.le_rk_ultralimit (((Λ.lawTo a.2).eventually_lt_rank l).mono fun i l => by simpa using l.le)

def limPoint : Point (FieldUltraproduct U fun i => lin (E i)) (lin L) := (exists_limPoint Λ).choose

theorem limPoint_graph (t : Tight U a) : limPoint Λ (ulim U fun i => (toOp _ (a i)).graph) = (toOp L (Λ a)).graph :=
  (exists_limPoint Λ).choose_spec a t

theorem limPoint_ran (t : Tight U a) (h : ∀ i, a i * a i = a i) : limPoint Λ (ulim U fun i => ran (a i)) = ran (Λ a) := by
  obtain ⟨φ, e⟩ := Pack.exists_ultraOp U E
  rw [ulim_ran_eq_range t.lies (e ⟨a, t⟩), ← range_toOp]
  exact (HasValue.range_eq (x := (limPoint Λ).toSpec) ((congrArg _ (e ⟨a, t⟩)).trans (limPoint_graph Λ t))
    ((map_mul ..).symm.trans (congrArg φ (Subtype.ext (funext h))))).symm

theorem ran_le_limPoint (t : Tight U a) {X : ∀ i, (lin (E i)).Sub Unit} [HasLim X] (h : ∀ᶠ i in U, ran (a i) ≤ X i) :
    ran (Λ a) ≤ limPoint Λ (ulim U X) := by
  have := hasLim_graph t.lies
  rw [← range_toOp, Op.range, ← limPoint_graph Λ t]
  refine ((limPoint Λ).map_le ..).trans ((limPoint Λ).mono ?_)
  rw [← Maass.ultralimit_map₂]
  exact Maass.ultralimit_mono₄ (h.mono fun i => (range_toOp _).trans_le)

theorem limPoint_linEmb {φ : ∀ i, K →ₒ E i} {ψ : K →ₒ L} (h : ∀ c, Tight U (φ · c) ∧ ψ c = Λ (φ · c)) (X : (lin K).Sub ι) :
    limPoint Λ (ulim U fun i => linEmb (φ i) X) = linEmb ψ X :=
  point_eq_linEmb (x := (limPoint Λ).comp (SitedFieldEmbedding.ulim U fun i => linEmb (φ i)).toPoint) (fun c => by simp [limPoint_graph Λ (h c).1, (h c).2]) X

@[simp] theorem limPoint_emb (φ : ∀ i, K →ᵥ E i) (X : (lin K).Sub ι) :
    limPoint Λ (ulim U fun i => linEmb (φ i).toOpHom X) = linEmb (Λ.emb φ).toOpHom X := limPoint_linEmb Λ (fun c => ⟨.image φ c, rfl⟩) X

theorem exists_projAlong_lim (X : ∀ i, (lin (E i)).Sub Unit) [HasLim X] :
    ∃ p : ∀ i, E i, Tight U p ∧ (∀ i, ProjAlong (X i) (p i)) ∧ ProjAlong (limPoint Λ (ulim U X)) (Λ p) := by
  obtain ⟨e, l, h⟩ := exists_idem_family X
  choose h j r using h
  obtain rfl := funext r
  have t : Tight U e := .of_v (s := 0) h l
  refine ⟨_, Tight.one.sub t, fun i => projAlong_one_sub (h i) (j i), ?_⟩
  rw [limPoint_ran Λ t j, Λ.map_sub .one t, Λ.map_one]
  exact projAlong_one_sub (Λ.le_v (.of_forall h)) (by simp [← Λ.map_mul t t, j])

theorem tendsto_lenQuot_lim (t : Tight U a) (X : ∀ i, (lin (E i)).Sub Unit) [HasLim X] (s : ℝ) :
    Tendsto (fun i => lenQuot s (X i) (a i)) U (𝓝 (lenQuot s (limPoint Λ (ulim U X)) (Λ a))) := by
  obtain l | l := le_total s 0
  · simp [lenQuot_of_nonpos l]
  obtain ⟨p, u, h, k⟩ := exists_projAlong_lim Λ X
  simp only [(h _).lenQuot l, k.lenQuot l, ← Λ.map_mul u t]
  exact ((Λ.lawTo (u.mul t)).tendsto_lenTo s).const_sub s

section
variable {c : ℝ} {φ : K →ₒ L} (h : Scales c φ) (s : ℝ) (X : (lin K).Sub Unit) (a : K)
include h

variable {X} in
theorem ProjAlong.scales {p} (k : ProjAlong X p) : ProjAlong (linEmb φ X) (φ p) :=
  ⟨h.v_nonneg_iff.2 k.int, by rw [← map_mul, k.idem], by simp [← k.ker]⟩

theorem rksQuot_scales : rksQuot s (linEmb φ X) (φ a) = rksQuot (s / c) X a := by
  obtain ⟨p, k⟩ := exists_projAlong X
  rw [k.rksQuot, (k.scales h).rksQuot, ← map_mul, h.rks_map]

theorem lenQuot_scales : lenQuot s (linEmb φ X) (φ a) = c * lenQuot (s / c) X a := by
  obtain l | l := le_total s 0
  · simp [lenQuot_of_nonpos l, lenQuot_of_nonpos (div_nonpos_of_nonpos_of_nonneg l h.pos.le)]
  obtain ⟨p, k⟩ := exists_projAlong X
  rw [k.lenQuot (div_nonneg l h.pos.le), (k.scales h).lenQuot l, ← map_mul, h.lenTo_map, mul_sub, mul_div_cancel₀ _ h.pos.ne']

end

theorem exists_lim_scales {φ : ∀ i, K →ₒ E i} {c : I → ℝ} (h : ∀ i, Scales (c i) (φ i)) (l : ∀ᶠ i in U, c i ≤ 1) :
    ∃ ψ : K →ₒ L, (∀ a, Tight U (φ · a) ∧ ψ a = Λ (φ · a)) ∧
      ∀ {ι : Type} [Finite ι] (X : (lin K).Sub ι), limPoint Λ (ulim U fun i => linEmb (φ i) X) = linEmb ψ X :=
  have t (a : K) : Tight U (φ · a) := (Tight.const a).scales h l
  ⟨(Λ.tightHom (fun i => (φ i).toNHom) t).toOpHom, fun a => ⟨t a, rfl⟩, limPoint_linEmb Λ fun a => ⟨t a, rfl⟩⟩

end Grand
