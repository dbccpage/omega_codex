import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Exponent.EquivariantFunctions
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Exponent.Support
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Inflation.CocycleRelation
noncomputable section
namespace ArtinSoluble.R.Exponent
open Setting DiscreteCohomology
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {T : D.Tower} {B B₀ : D.Layer}
  {A V : Type} [CommRing A] [AddCommGroup V] [Module A V] {ρ : Representation A D.GK V}
  {lam : ℤ_[p]ˣ} {𝔫 : Ideal A} {I : Iota T lam 𝔫 ρ} {e : V ≃ₗ[A] (ZMod p → A ⧸ 𝔫)}

variable (T B₀) in
def SplitFieldsFixingSubgroup : Subgroup (GaloisGroupKc D) where
  carrier := {x | x.1 ∈ D.K1 ∧ ∀ B, T.Ext (pPlaces p) B₀ B → x.1 ∈ B.U}
  one_mem' := ⟨one_mem D.K1, fun B _ => one_mem B.U⟩
  mul_mem' a b := ⟨D.K1.mul_mem a.1 b.1, fun B h => B.U.mul_mem (a.2 B h) (b.2 B h)⟩
  inv_mem' a := ⟨D.K1.inv_mem a.1, fun B h => B.U.inv_mem (a.2 B h)⟩

instance : (SplitFieldsFixingSubgroup T B₀).Normal :=
  ⟨fun _ a g => ⟨D.layerK1.conj_mem g g.2 _ a.1, fun B h => B.conj_mem g g.2 _ (a.2 B h)⟩⟩

def toK (x : SplitFieldsFixingSubgroup T B₀) : D.GK := ⟨x.1.1, D.K1_le_K x.2.1⟩
@[simp] theorem coe_toGaloisGroupK (x : SplitFieldsFixingSubgroup T B₀) : (toK x : 𝔾 p) = x.1.1 := rfl
theorem toGaloisGroupK_conjNormal (d : GaloisGroupKc D) (x : SplitFieldsFixingSubgroup T B₀) : toK (MulAut.conjNormal d x) = cj d (toK x) := rfl
theorem toGaloisGroupK_mem_layer (x : SplitFieldsFixingSubgroup T B₀) (h : T.Ext (pPlaces p) B₀ B) : (toK x : 𝔾 p) ∈ (B ⊓ D.layerK1).U :=
  ⟨x.2.2 B h, x.2.1⟩

variable (I B₀) in
def Graph (a : SplitFieldsFixingSubgroup T B₀ → V) (a' : SplitFieldsFixingSubgroup T B₀ → A ⧸ 𝔫) : Prop :=
  ∃ B h ψ, T.Ext (pPlaces p) B₀ B ∧ I.rel B h ψ ∧ a = (fun x => h (toK x)) ∧ a' = fun x => ψ (toK x)

theorem trivialOn (F : I.Full e B) : TrivialOn ρ (B ⊓ D.layerK1).U := fun g h => F.trivial g h.1 h.2

theorem isEquivariantFor_coeff (tr : TrivialOn ρ (B ⊓ D.layerK1).U) {h} (z : h ∈ Z1 ρ B.U) {x : D.GK}
    (hx : (x : 𝔾 p) ∈ (B ⊓ D.layerK1).U) : IsEquivariantFor ρ B fun d => h (cj d x) := by
  intro b hb d
  have m : ∀ d, (cj d x : 𝔾 p) ∈ (B ⊓ D.layerK1).U := fun d => Layer.conj_mem _ d.1 d.2 _ hx
  have a := z.2 (cj (inc b * d) x) b (m _).1 hb
  rw [show cj (inc b * d) x * b = b * cj d x by ext; simp [mul_assoc], z.2 _ _ hb (m _).1,
    tr _ (m _), add_comm] at a
  exact (add_right_cancel a).symm

theorem exists_vanish {h} (z : h ∈ Z1 ρ B.U) :
    ∃ U : LimitField p, ∀ x : D.GK, (x : 𝔾 p) ∈ U → h x = 0 := by
  obtain ⟨U, hU⟩ := z.1
  exact ⟨U.toOpenSubgroup ⊓ B.U, fun x hx => by
    simpa [Z1.map_one z] using hU 1 x (Subgroup.one_mem _) hx.2 hx.1⟩

variable (h₀ : T.Bot B₀) (F : ∀ B, T.Ext (pPlaces p) B₀ B → I.Full e B)
include h₀ F

theorem isSemilinear : IsSemilinear p lam MulAut.conjNormal (Graph B₀ I)
    {f | ∃ B, T.Ext (pPlaces p) B₀ B ∧ IsEquivariantFor ρ B f} (D.K.toSubgroup.subgroupOf _) (grp D.layerK1)
    (grp '' {B | T.Ext (pPlaces p) B₀ B}) where
  torsion v := by rw [← Nat.cast_smul_eq_nsmul A]; exact I.kills _ I.p_mem v
  nonempty := ⟨_, _, B₀, 0, 0, h₀.ext_self, (F _ h₀.ext_self).coboundary 0 (zero_mem _), rfl, rfl⟩
  add := by
    rintro _ _ _ _ ⟨B, h, ψ, x, r, rfl, rfl⟩ ⟨B', h', ψ', x', r', rfl, rfl⟩
    exact ⟨_, _, _, x.inf x', I.add (I.anti r (x.inf x').bot inf_le_left)
      (I.anti r' (x.inf x').bot inf_le_right), rfl, rfl⟩
  mul := by
    rintro _ _ ⟨B, h, ψ, b, r, rfl, rfl⟩ x y
    refine ((I.cocycle r).1.2 _ _ (toGaloisGroupK_mem_layer x b).1 (toGaloisGroupK_mem_layer y b).1).trans ?_
    rw [trivialOn (F B b) _ (toGaloisGroupK_mem_layer x b)]
  mul' := by
    rintro _ _ ⟨B, h, ψ, b, r, rfl, rfl⟩ x y
    exact (I.char r).1.2 (toK x) (toK y) (toGaloisGroupK_mem_layer x b) (toGaloisGroupK_mem_layer y b)
  loc := by
    rintro _ _ ⟨B, h, ψ, b, r, rfl, rfl⟩ x H
    exact (F B b).loc r _ (toGaloisGroupK_mem_layer x b).1 x.2.1 fun d hd => H ⟨d, hd⟩
  mem := by
    rintro _ _ ⟨B, h, ψ, b, r, rfl, rfl⟩ x
    exact ⟨B, b, isEquivariantFor_coeff (trivialOn (F B b)) (I.cocycle r).1 (toGaloisGroupK_mem_layer x b)⟩
  free := by
    rintro f _ _ _ _ ⟨B, b, hf⟩ ⟨_, h, _, -, r, rfl, -⟩ ⟨_, k, _, -, s, rfl, -⟩ x x'
    obtain ⟨U, hU⟩ := exists_vanish (I.cocycle r).1
    obtain ⟨U', hU'⟩ := exists_vanish (I.cocycle s).1
    obtain ⟨B', b', u, hu, kill, y, hy, val⟩ := exists_free
      (fun v => by rw [← Nat.cast_smul_eq_nsmul A]; exact I.kills _ I.p_mem v) b.bot
      (trivialOn (F B b)) hf (U ⊓ U') (fun i : Bool => toK (cond i x x'))
      fun _ b' _ => toGaloisGroupK_mem_layer _ (b.trans b')
    obtain ⟨ψ, t⟩ := (F _ (b.trans b')).total u hu
    exact ⟨_, _, ⟨inc y, hy.2, fun B b => Tower.mem_H.1 hy.1 B b.bot⟩,
      ⟨B', u, ψ, b.trans b', t, rfl, rfl⟩, fun d => (val d).2, kill true, kill false,
      fun d => hU _ (val d).1.1, fun d => hU' _ (val d).1.2⟩
  normal₁ := inferInstance
  normal := by rintro _ ⟨B, -, rfl⟩; infer_instance
  le := by rintro _ ⟨B, -, rfl⟩ x hx; exact B.le_K hx
  smooth := fun f ⟨B, b, hf⟩ => ⟨_, ⟨B, b, rfl⟩, hf.inv (trivialOn (F B b))⟩
  smul_mem := by
    rintro f ⟨B, b, hf⟩ _ ⟨B', b', rfl⟩ ν
    exact ⟨_, b.inf b', hf.smul inf_le_left inf_le_right ν⟩
  central := by
    rintro _ ⟨B, b, rfl⟩ g hg d hd
    exact b.bot.bottom.isAnticyclotomic.abelian d hd g (D.K1_le_K hg)
  inverted := by
    rintro _ ⟨B, b, rfl⟩ g hg d hd
    have k := (D.mem_Kc.1 d.2).resolve_left hd
    have := mul_mem (B.conj_mem _ D.conjugation_mem_conjugationFixedField _ (b.bot.bottom.isAnticyclotomic.abelian _ k g (D.K1_le_K hg)))
      (b.bot.bottom.isAnticyclotomic.inverts g (D.K1_le_Kω hg))
    change d.1 * g.1 * d.1⁻¹ * g.1 ∈ B.U
    simpa [mul_assoc] using this
  pow_mem := by rintro _ ⟨B, -, rfl⟩ g hg; exact exists_pow_mem B (g := g.1) (D.K1_le_Kω hg)
  large := by
    rintro _ ⟨B, b, rfl⟩ n
    obtain ⟨g, hg, B', b', H⟩ := exists_large h₀ (B ⊓ D.layerK1) n
    exact ⟨inc ⟨g, B.le_K hg.1⟩, hg, _, ⟨B', b', rfl⟩, H⟩
  semi := by
    rintro _ _ ⟨B, h, ψ, b, r, rfl, rfl⟩ _ ⟨B', b', rfl⟩ g hg n
    obtain ⟨g, rfl⟩ : ∃ k, inc k = g := ⟨⟨g, D.K1_le_K hg.2⟩, rfl⟩
    obtain ⟨m, hm⟩ := I.conj r
    obtain ⟨l, hl⟩ : ∃ l : ℕ, (p : ℤ_[p]) ^ (n + m) ∣ lam - l :=
      ⟨_, Ideal.mem_span_singleton.1 (PadicInt.appr_spec _ _)⟩
    have gL : (g : 𝔾 p)⁻¹ ∈ (B' ⊓ D.layerK1).U := inv_mem hg
    refine ⟨l, (pow_dvd_pow _ (by omega)).trans hl, B, _, _, b,
      hm l ((pow_dvd_pow _ (by omega)).trans hl) g⁻¹ (g⁻¹ ^ l) gL.2 (map_pow _ _ _), ?_, ?_⟩ <;>
      funext x <;> simp only [toGaloisGroupK_conjNormal]
    · rw [trivialOn (F B' b') _ (Subgroup.pow_mem _ gL l)]; congr 1; ext; simp
    · congr 1; ext; simp

open Topology in
omit h₀ in
theorem vanish_of_vanish (b : T.Ext (pPlaces p) B₀ B) {h ψ} (r : I.rel B h ψ)
    (H : ∀ x : SplitFieldsFixingSubgroup T B₀, ψ (toK x) = 0) (x : SplitFieldsFixingSubgroup T B₀) : h (toK x) = 0 := by
  have : Nonempty {B // T.Ext (pPlaces p) B₀ B} := ⟨⟨B, b⟩⟩
  obtain ⟨B', hB'⟩ := exists_subset_nhds_of_compactSpace (U := {g | ψ g = 0})
    (V := fun B : {B // T.Ext (pPlaces p) B₀ B} => {g : D.GK | (g : 𝔾 p) ∈ (B.1 ⊓ D.layerK1).U})
    (fun B B' => ⟨⟨_, B.2.inf B'.2⟩, fun _ h => ⟨h.1.1, h.2⟩, fun _ h => ⟨h.1.2, h.2⟩⟩)
    (fun B => (B.1 ⊓ D.layerK1).U.isClosed.preimage continuous_subtype_val) <| mem_nhdsSet_iff_forall.2 fun y hy => by
      rw [Set.mem_iInter] at hy
      obtain ⟨U, hU⟩ := (I.char r).1.1
      have o : IsOpen {g : D.GK | ((y⁻¹ * g : D.GK) : 𝔾 p) ∈ U.toOpenSubgroup ⊓ (B ⊓ D.layerK1).U} :=
        (OpenSubgroup.isOpen _).preimage (by fun_prop)
      filter_upwards [o.mem_nhds (by rw [Set.mem_setOf_eq, inv_mul_cancel]; exact one_mem _)] with g hg
      have := hU y _ (hy ⟨B, b⟩) hg.2 hg.1
      rw [mul_inv_cancel_left] at this
      exact this.trans (H ⟨inc y, (hy ⟨B, b⟩).2, fun B b => (hy ⟨B, b⟩).1⟩)
  have b' := b.inf B'.2
  obtain ⟨v, hv⟩ := I.inj (I.congr (I.anti r b'.bot inf_le_left) (fun _ _ => rfl)
    fun g a c => hB' ⟨a.2, c⟩)
  rw [hv _ (toGaloisGroupK_mem_layer x b').1, trivialOn (F B b) _ (toGaloisGroupK_mem_layer x b), sub_self]

theorem exists_value (v : V) :
    ∃ B h ψ, T.Ext (pPlaces p) B₀ B ∧ I.rel B h ψ ∧ ∃ x : SplitFieldsFixingSubgroup T B₀, h (toK x) = v := by
  classical
  obtain ⟨_, _, y, ⟨B, h, ψ, b, r, rfl, -⟩, H⟩ := (isSemilinear h₀ F).exists_coeff
    (f := fun d => if h : d.1 ∈ D.K then ρ ⟨d, h⟩ v else 0) ⟨B₀, h₀.ext_self, fun b _ d => by
      have : (inc b * d).1 ∈ D.K ↔ d.1 ∈ D.K := D.K.toSubgroup.mul_mem_cancel_left b.2
      by_cases h : d.1 ∈ D.K
      · simp only [dif_pos h, dif_pos (this.2 h), ← Module.End.mul_apply, ← map_mul]; rfl
      · simp only [dif_neg h, dif_neg (mt this.1 h), map_zero]⟩
  refine ⟨B, h, ψ, b, r, _, (H 1).trans ((dif_pos (one_mem D.K)).trans ?_)⟩
  exact congr($(map_one ρ) v)

end ArtinSoluble.R.Exponent
