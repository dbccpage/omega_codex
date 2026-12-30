import Gln.GaussianModel.Arakelov.MatrixModules.BundleCount
import Gln.GaussianModel.Arakelov.MatrixModules.SegreRegularity

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov
open Filter Function RamanujanBound RamanujanBound.Variety Arakelov.Graded Graded.Mod
open Maass (Scale)
open GaussianFoundations (Site)
open QuaternionForms (Gauge)
open Fintype (card)
open scoped ENNReal
variable {τ : Scale} {k σ K Λ Λ' : Type} [CommRing k] [Countable k] [Ring K] {X Y : Variety k} [X.Projective] [Y.Projective] {r s t c n : ℕ} {a b e g : X.G} {V W : ℕ+ → Type}

variable (Λ V) in
structure UniformIndexEmbedding where
  κ : Type
  [fintype : Fintype κ]
  [dec : DecidableEq κ]
  emb (n : ℕ+) : V n ↪ κ × (Λ → Fin n)

attribute [instance] UniformIndexEmbedding.fintype UniformIndexEmbedding.dec

namespace UniformIndexEmbedding

abbrev place (P : UniformIndexEmbedding Λ V) (τ : Scale) : Place Λ (V <| τ.unit ·) :=
  ⟨P.κ, fun _ v => (P.emb _ v).1, fun i v => (P.emb (τ.unit i) v).2, .of_forall fun _ _ _ a b => (P.emb _).injective (Prod.ext a b)⟩

abbrev prod (P : UniformIndexEmbedding Λ V) (Q : UniformIndexEmbedding Λ' W) : UniformIndexEmbedding (Λ ⊕ Λ') fun n => V n × W n :=
  ⟨P.κ × Q.κ, fun n => ⟨fun v => (((P.emb n v.1).1, (Q.emb n v.2).1), Sum.elim (P.emb n v.1).2 (Q.emb n v.2).2), fun _ _ e =>
    Prod.ext ((P.emb n).injective (Prod.ext congr($e.1.1) congr($e.2 ∘ .inl))) ((Q.emb n).injective (Prod.ext congr($e.1.2) congr($e.2 ∘ .inr)))⟩⟩

@[irreducible] def of [∀ n, Fintype (V n)] (h : ∃ C, ∀ n : ℕ+, card (V n) ≤ C * n ^ r) : UniformIndexEmbedding (Fin r) V :=
  ⟨Fin h.choose, fun n => (Embedding.nonempty_of_card_le (by simpa using h.choose_spec n)).some⟩

end UniformIndexEmbedding

namespace Digit

theorem adm_map (p : Variety.Map Y X) {x} (h : (adm τ X).deg a x) : (adm τ Y).deg (p.deg a) (p.ring <| x ·) :=
  ⟨h.1.map _, h.2.mono fun _ m => by simpa using p.map_mem m⟩

variable (τ) in
@[simps] def pull (p : Variety.Map Y X) : (adm τ X).graded.Map (adm τ Y).graded := ⟨Legs.mapRing fun _ => p.ring, p.deg, (Legs.map_mem · _ (adm_map p))⟩

variable (X r) in
structure Tuple where
  deg : X.G
  val : Fin (r + 1) → X.A
  mem (j) : val j ∈ X.deg deg

namespace Tuple
variable (x : Tuple X r) (y : Tuple X s)

abbrev of (x : X.System (Fin (r + 1))) : Tuple X r := ⟨x.deg, x.val, x.mem⟩
abbrev pull (p : Variety.Map Y X) : Tuple Y r := ⟨p.deg x.deg, (p.ring <| x.val ·), fun j => p.map_mem (x.mem j)⟩
abbrev forms (τ : Scale) : (adm τ X).Axes r := ⟨⊤, x.deg, trivial, fun j i => x.val j ^ τ.N i, fun j => adm_pow (x.mem j)⟩
abbrev axes (τ : Scale) := (x.forms τ).graded

def Divides : Prop := ∀ j, ∃ i, ∃ f ∈ X.deg (y.deg - x.deg), y.val j = x.val i * f

theorem Divides.rfl : x.Divides x := fun j => ⟨j, 1, by simpa using X.one_mem⟩

variable {x y} in
theorem Divides.axes (h : x.Divides y) : (x.axes τ).Divides (y.axes τ) := fun j => have ⟨i, _, m, e⟩ := h j
  ⟨i, _, Legs.const_mem (adm_pow m), by simp only [e, mul_pow, ← map_mul]; rfl⟩

abbrev prod : Tuple X ((r + 1) * s + r) := ⟨x.deg + y.deg, fun j => x.val (Axes.pairs j).1 * y.val (Axes.pairs j).2, fun _ => X.mul_mem (x.mem _) (y.mem _) rfl⟩

theorem axes_prod : (x.prod y).axes τ = (x.axes τ).prod (y.axes τ) := by simp only [axes, Forms.Axes.graded, Axes.prod, mul_pow, ← map_mul]; rfl

theorem koszulInexactness_comap_digit_pull (T : (adm τ Y).graded.Mod K) (μ p d h) : (T.comap (Digit.pull τ p) d h).koszulDefect μ (x.axes τ) a = T.koszulDefect μ ((x.pull p).axes τ) (d a) := by
  rw [koszulDefect, homology_comap _ _ _ _ _ ((x.axes τ).form_mem a)]
  refine congrArg₂ _ (by simp) (funext fun U => ?_)
  simpa [Axes.from, sub_eq_iff_eq_add'] using (h a ((x.axes τ).from a U)).symm

end Tuple

variable (X) in
structure Subbundle extends Arrow X where
  legs : ℕ
  [decV (m : ℕ+) : DecidableEq (toArrow.V m)]
  [decW (m : ℕ+) : DecidableEq (toArrow.W m)]
  rows : UniformIndexEmbedding (Fin legs) toArrow.V
  cols : UniformIndexEmbedding (Fin legs) toArrow.W
  matrices : Matrices X PNat.val (toArrow.b - toArrow.a) mat

attribute [instance] Subbundle.decV Subbundle.decW

theorem Matrices.along {f : ∀ n, Matrix (V n) (W n) X.A} (h : Matrices X PNat.val g f) (p : Variety.Map Y X) {e} (k : p.deg g = e := by simp) :
    Matrices Y PNat.val e fun n => (f n).map p.ring :=
  ⟨digits₂_iff.2 ((digits₂_iff.1 h.1).map p.ring), fun n v w => by simpa [k] using p.map_mem (h.2 n v w)⟩

namespace Subbundle
variable (B : Subbundle X) {f f' : X.A}

abbrev pull (p : Variety.Map Y X) : Subbundle Y := ⟨B.toArrow.pull p, B.legs, B.rows, B.cols, B.matrices.along p⟩

def Split (c : ℕ) (g : X.G) (f : X.A) : Prop :=
  ∃ h, Matrices X PNat.val (c • g - (B.b - B.a)) h ∧ ∀ n, B.mat n * (h n : Matrix (B.W n) (B.V n) X.A) * B.mat n = f ^ (c * n) • B.mat n

section
variable {B}
theorem Split.pull (h : B.Split c g f) (p : Variety.Map Y X) : (B.pull p).Split c (p.deg g) (p.ring f) := have ⟨_, m, e⟩ := h
  ⟨_, m.along p, fun n => by simp only [← Matrix.map_mul, e]; ext; simp⟩

theorem Split.mul (h : B.Split c g f) (m : f' ∈ X.deg (e - g)) : B.Split c e (f * f') := have ⟨h, p, e⟩ := h
  ⟨fun n => f' ^ (c * n) • h n, ⟨digits₂_iff.2 (.mul (.power _ (.times c)) (digits₂_iff.1 p.1)), fun n v w => X.mul_mem (X.pow_mem m _) (p.2 n v w) (by module)⟩,
    fun n => by simp [e, smul_smul, mul_pow, mul_comm]⟩
end

variable (L : Layout (Fin B.legs)) (T : (adm τ X).graded.Mod K) {S U : (adm τ X).graded.Mod K} (μ : Gauge K)

abbrev sub := (T.arrowHom L (B.rows.place τ) (B.cols.place τ) B.matrices.germ).ker

def obj : (adm τ X).graded.Mod K := (B.sub L T).mod

theorem length_le : (B.obj L T).length μ a ≤ card B.rows.κ * T.length μ (B.a + a) :=
  (Sub.length_mod ..).trans_le ((μ.mono_left le_top).trans ((L.times _ (B.rows.place τ)).length_le μ))

theorem len_add {T : (adm τ X).graded.Mod K} (L) (fin : T.length μ (B.a + a) ≠ ⊤) : (B.obj L T).len μ a + (T.rank μ B.legs (B.a + a) (B.b + a) (B.mat <| τ.unit ·)).toReal =
    (T.times L (B.rows.place τ)).len μ (B.a + a) := by
  have e := (add_comm ..).trans (μ.range_add_ker (T.arrow L (B.rows.place τ) (B.cols.place τ) (B.a + a) (B.b + a) (B.mat <| τ.unit ·)))
  rw [length_range μ B.matrices.germ.cast (n := B.legs)] at e
  have := ENNReal.add_ne_top.1 (e.trans_ne (ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) fin) ((L.times _ (B.rows.place τ)).length_le μ)))
  exact .trans (congrArg (ENNReal.toReal · + _) (Sub.length_mod ..)) ((ENNReal.toReal_add this.1 this.2).symm.trans (congrArg _ e))

variable {T} {φ : S.Hom T} {ψ : T.Hom U}

def map (φ : S.Hom T) : (B.obj L S).Hom (B.obj L T) := (B.sub L T).lift ((((L.times _ (B.rows.place τ)).map φ).twist _).comp (B.sub L S).incl) fun _ m =>
  (map_arrow φ B.matrices.germ.cast m.1).symm.trans ((congrArg _ m.2).trans (map_zero _))

theorem injective (h : ∀ a, Injective (φ a)) (a) : Injective (B.map L φ a) := fun _ _ e => Subtype.ext ((L.times _ _).injective (h _) congr($e.1))

theorem exact (h : ∀ a, Mod.Short φ ψ a) (a) : Function.Exact (B.map L φ a) (B.map L ψ a) := fun m => by
  refine Subtype.ext_iff.trans (((L.times _ (B.rows.place τ)).exact (h _).2 m.1).trans ⟨fun ⟨s, e⟩ => ⟨⟨s, ?_⟩, Subtype.ext e⟩, fun ⟨s, e⟩ => ⟨s.1, congr($e.1)⟩⟩)
  exact (L.times _ (B.cols.place τ)).injective (h _).1 ((map_arrow φ B.matrices.germ.cast s).trans (e ▸ Eq.trans m.2 (map_zero _).symm))

theorem splits {x : Tuple X r} (split : ∀ j, B.Split c x.deg (x.val j)) (onto : ∀ a, Surjective (φ a)) :
    Mod.Splits (x.axes τ) c (B.sub L T) ((B.sub L T).incl.comp (B.map L φ)).range := (x.forms τ).splits T L _ _ _ (by rintro _ _ ⟨m, rfl⟩; exact Subtype.prop _) fun j => by
  obtain ⟨k, v, e⟩ := split j
  have u : Entries ((adm τ X).deg (c • x.deg)) fun i => (x.val j ^ τ.N i) ^ c • 1 - B.mat (τ.unit i) * k _ :=
    .sub (.smul (.one (adm τ X).one) ((adm τ X).mul_mem ((adm τ X).pow_mem (adm_pow (x.mem j)) c) ·)) (B.matrices.germ.comp (B.cols.place τ) v.germ (add_sub_cancel ..))
  refine ⟨_, _, u, v.germ, by simp, fun _ m => ?_⟩
  obtain ⟨m, rfl⟩ := (L.times _ (B.rows.place τ)).surjective (onto _) m
  refine ⟨⟨_, ?_⟩, map_arrow φ u.cast m⟩
  exact (arrow_arrow u.cast B.matrices.germ.cast m).trans ((arrow_congr (u.comp (B.rows.place τ) B.matrices.germ)
    (.of_forall fun i => by simp [Matrix.sub_mul, e, pow_mul']) m).trans (arrow_zero m))

theorem bound {x : Tuple X r} (split : ∀ j, B.Split c x.deg (x.val j)) {ε} (h : ∀ q : ℤ, |q| ≤ Axes.span r c → T.koszulDefect μ (x.axes τ) (B.a + (a + q • x.deg)) ≤ ε) :
    (B.obj L T).koszulDefect μ (x.axes τ) a ≤ (Axes.cost r c * card B.rows.κ : ℕ) * ε ∧
      ∀ {S} (φ : Hom S T), (∀ a, Surjective (φ a)) → μ ⊤ (B.map L φ a).range ≤ (Axes.cost r c * card B.rows.κ : ℕ) * ε := by
  have : Axes.cost r c * ((T.times L (B.rows.place τ)).twist B.a).defect μ (x.axes τ) ((x.axes τ).near (Axes.span r c) {a}) ≤ (Axes.cost r c * card B.rows.κ : ℕ) * ε := by
    rw [Nat.cast_mul, mul_assoc]
    refine mul_le_mul' le_rfl (iSup₂_le ?_)
    rintro _ ⟨_, rfl, q, l, rfl⟩; exact (koszulDefect_twist ..).trans_le ((T.koszulDefect_times_le μ L _ _).trans (mul_le_mul' le_rfl (h q l)))
  exact ⟨((B.splits L (φ := .id T) split fun _ => surjective_id).le μ a).2.trans this, fun φ s => (((B.splits L split s).le μ a).1.trans this).trans'
    (μ.le_of_map ((B.sub L T).incl a) (fun m _ => m.2) fun _ _ ⟨m, e⟩ => ⟨m, Subtype.ext e⟩)⟩

end Subbundle
end Digit
end Arakelov
