import Gln.GaussianModel.FormsAsCovers.FibrePowers.Bands.RelationDivisor
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Bands.Null
import Gln.GaussianModel.Foundations.CurveSquare.Curve.Factor
import Gln.GaussianModel.Foundations.Zeros.Crossings.SectionsOfSums
import Gln.GaussianModel.Foundations.Graphs.Boxes.Sorting
noncomputable section
namespace FormsAsCovers.Powers.Bands
open GaussianFoundations GaussianFoundations.Galois Rules Lin.Sub Sheaf Places Graphs Filter Topology MeasureTheory GaussianFoundations.Flow
open Maass (GraphIso)
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : GaussianFoundations.Flow} {c : GaussianFoundations.Curve L Z} {ι : Type} [Finite ι] {θ θ' α β : Z → ℝ} {δ ε η : ℝ}

def NearIso {Ω : Lin} [Ranked Ω] (R : Ω.Sub (Unit ⊕ Unit)) (ε : ℝ) : Prop := 1 - ε ≤ rk R ∧ rk (R.comap .inl) ≤ ε ∧ rk (R.comap .inr) ≤ ε

theorem NearIso.mono {Ω : Lin} [Ranked Ω] {R : Ω.Sub (Unit ⊕ Unit)} (h : NearIso R δ) (l : δ ≤ ε) : NearIso R ε :=
  ⟨by linarith [h.1], h.2.1.trans l, h.2.2.trans l⟩

theorem nearIso_ratio {Ω : Lin} [Ranked Ω] {K N N' : Ω.Sub ι} {Φ Ψ : Ω.Sub (ι ⊕ Unit)} (p : GraphIso Φ ⊥ N ⊥ ⊤) (q : GraphIso Ψ ⊥ N' ⊥ ⊤) (k : rk K = Nat.card ι - 1)
    (a : Nat.card ι - ε ≤ rk (N ⊔ K)) (b : Nat.card ι - ε ≤ rk (N' ⊔ K)) : NearIso (ratio K Φ Ψ) ε := by
  have r {Φ : Ω.Sub (ι ⊕ Unit)} {N} (p : GraphIso Φ ⊥ N ⊥ ⊤) (X) : rk (Φ.relImage X) = rk X + 1 - rk (N ⊔ X) := by
    have e := (rk_map_fst_add (R := Φ)).trans (rk_map_snd_add (R := Φ)).symm
    simp only [p.source, p.kernel, p.target, p.slack, rk_bot, rk_top, Nat.card_unique, Nat.cast_one] at e
    rw [rk_relImage, p.source, p.kernel, p.slack, inf_bot_eq, rk_bot, rk_bot, inf_comm]; linarith [rk_sup_add_inf N X]
  have l₁ : (ratio K Φ Ψ).comap .inl ≤ Φ.relImage K := fun x m => by
    obtain ⟨u, v, h, i, j⟩ := rel_ratio.1 (show (ratio K Φ Ψ).Rel x 0 by simpa [Lin.Sub.Rel] using m)
    obtain rfl : v = 0 := mem_bot.1 (q.kernel.le (by simpa [Lin.Sub.Rel] using i))
    exact mem_relImage.2 ⟨u, by simpa using j, h⟩
  have l₂ : (ratio K Φ Ψ).comap .inr ≤ Ψ.relImage K := fun x m => by
    obtain ⟨u, v, h, i, j⟩ := rel_ratio.1 (show (ratio K Φ Ψ).Rel 0 x by simpa [Lin.Sub.Rel] using m)
    obtain rfl : u = 0 := mem_bot.1 (p.kernel.le (by simpa [Lin.Sub.Rel] using h))
    exact mem_relImage.2 ⟨v, by simpa using j, i⟩
  have l₃ : Φ.relImage (N' ⊔ K) ≤ (ratio K Φ Ψ).map .fst := fun x m => by
    obtain ⟨_, m, h⟩ := mem_relImage.1 m
    obtain ⟨v, k, w, n, rfl⟩ := Lin.Sub.mem_sup.1 m
    obtain ⟨u, o, rfl⟩ := Lin.Sub.mem_map.1 (q.source.ge k)
    exact Lin.Sub.mem_map.2 ⟨_, rel_ratio.2 ⟨_, _, h, mem_iff_rel.1 o, by simpa using n⟩, by simp⟩
  replace l₁ := rk_mono l₁; replace l₂ := rk_mono l₂; replace l₃ := rk_mono l₃
  rw [r p] at l₁ l₃; rw [r q] at l₂
  exact ⟨by linarith [rk_map_le .fst (ratio K Φ Ψ), rk_le_card (N ⊔ (N' ⊔ K))], by linarith, by linarith⟩

theorem excMod_pow_le {J : L.Place → ℝ} (i : Integrable J) (p : 0 ≤ᵐ[volume] J) {K B Y : L.Sub Unit} {S} (k : Bdl K) (b : Bdl B) (y : Bdl Y) (oK : On Sᶜ K) (oB : On S B)
    (oY : On S Y) (h : excMod J B Y ≤ 0) : excMod J ((K ⊔ B).pow ι) ((K ⊔ Y).pow ι) ≤ 0 := by
  have ind {B : L.Sub Unit} (o : On S B) : Indep K B := Indep.symm ⟨S, o, oK⟩
  have e : sheaf ((K ⊔ B).pow ι) ⊔ sheaf ((K ⊔ Y).pow ι) = sheaf (K.pow ι) ⊔ (sheaf B ⊔ sheaf Y).pow ι := by
    rw [sheaf_pow (Bdl.sup k b), sheaf_pow (Bdl.sup k y), sheaf_pow k, Cross.sheaf_sup_indep (ind oB) k b, Cross.sheaf_sup_indep (ind oY) k y, ← pow_sup, ← pow_sup,
      ← sup_sup_distrib_left]
  rw [excMod_eq i p b y] at h
  rw [excMod_eq i p (by in_class) (by in_class), e, Boxes.lenMod_sup_pow i p (by in_class) ⟨S, Class.sup _ (lies_sheaf oB) (lies_sheaf oY), lies_sheaf (by in_class)⟩]
  simp only [exc, top_sup_eq, rk_top, rk_pow, (ind oY).rk_sup]
  linarith [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (Nat.cast_nonneg (Nat.card ι)) (sub_nonneg.2 (rk_le_one K))) h]

variable [RegularDivisors L] [MovingDivisors c] [PurePlaces c] [Graphs c] [GraphHeights c] [GraphBoxes c]

section
variable {X Y N : L.Sub ι} (x : c.Alg X) (y : c.Alg Y)
variable (c) in
def joint (X Y : L.Sub ι) : ℝ := limUnder (cocompact Z) fun u => rk (X ⊔ c.tr u Y)

include x y
theorem eventually_joint : ∀ᶠ p : c.Point in c.generic, rk (X ⊔ p Y) = joint c X Y ∧ Tendsto (fun u => rk (X ⊔ c.tr u Y)) (cocompact Z) (𝓝 (joint c X Y)) := by
  filter_upwards [distant_inf c x y, c.eventually_dom y] with p t d
  have e (Y) : rk (X ⊔ Y) = rk X + rk Y - rk (X ⊓ Y) := eq_sub_of_add_eq (rk_sup_add_inf ..)
  have : Tendsto (fun u => rk (X ⊔ c.tr u Y)) (cocompact Z) (𝓝 (rk (X ⊔ p Y))) := by
    simpa only [e, c.rk_tr, show rk (p Y) = _ from p.emb.rk_eq d] using t.const_sub (rk X + rk Y)
  rw [joint, this.limUnder_eq]; exact ⟨rfl, this⟩

theorem joint_comm : joint c Y X = joint c X Y := by
  refine Tendsto.limUnder_eq (((eventually_joint x y).exists.choose_spec.2.comp (Homeomorph.inv Z).map_cocompact.le).congr fun u => ?_)
  refine (c.rk_tr u _).symm.trans ?_
  rw [PHom.map_sup _ x (c.alg_tr _ y), sup_comm]; simp

theorem joint_tr (z z') : joint c (c.tr z X) (c.tr z' Y) = joint c X Y := by
  have h {X Y : L.Sub ι} (x : c.Alg X) (y : c.Alg Y) (z) : joint c X (c.tr z Y) = joint c X Y :=
    Tendsto.limUnder_eq (((eventually_joint x y).exists.choose_spec.2.comp (Homeomorph.mulLeft z).map_cocompact.le).congr (by simp))
  rw [h (c.alg_tr z x) y, joint_comm y (c.alg_tr z x), h y x, joint_comm x y]

theorem joint_swap (n : c.C N) : joint c (N ⊔ Y) X = joint c (N ⊔ X) Y := by
  rw [joint_comm x (Class.sup _ (c.alg_of_const n) y), joint, joint]
  congr 1; ext u; rw [PHom.map_sup _ (c.alg_of_const n) y, sup_comm N, sup_assoc]; simp [n]
end

variable (c) in
structure Eqn where
  n : ℕ
  (K₁ K₂ : L.Sub Unit)
  indep : Indep K₁ K₂
  (Φ Ψ : L.Sub (Fin n ⊕ Unit))
  mem₁ : c.Alg K₁ ∧ Bdl K₁
  mem₂ : c.Alg K₂ ∧ Bdl K₂
  const : c.C Φ ∧ c.C Ψ

namespace Eqn
variable (e : Eqn c)
def swap : Eqn c := { e with K₁ := e.K₂, K₂ := e.K₁, indep := e.indep.symm, mem₁ := e.mem₂, mem₂ := e.mem₁ }

def slice (z z' : Z) (y : c.Point) : L.Sub (Unit ⊕ Unit) := ratio (c.tr z (e.K₁.pow _) ⊔ y (c.tr z' (e.K₂.pow _))) e.Φ e.Ψ

def degree : ℝ := e.n * ((1 - rk e.K₂) * ht e.K₁)

def Cuts (θ : Z → ℝ) (ε : ℝ) : Prop :=
  ∀ z z', ∀ᶠ y : c.Point in c.generic, NearIso (e.slice z z' y) ε ∧ HasDiv (y.graph (carry z z' θ)) (e.slice z z' y) (Z.exp z * ε)

theorem Cuts.mono {e : Eqn c} (h : e.Cuts θ δ) (l : δ ≤ ε) : e.Cuts θ ε := fun z z' =>
  (h z z').mono fun _ h => ⟨h.1.mono l, h.2.mono (mul_le_mul_of_nonneg_left l (Z.exp_pos z).le)⟩
end Eqn

theorem HasDiv.graph {y : c.Point} {R : L.Sub (Unit ⊕ Unit)} (h : HasDiv (y.graph θ) R δ) (f : y.Fine) (i : Integrable θ) (i' : Integrable θ') :
    HasDiv (y.graph θ') R (δ + ∫ σ, |θ' σ - θ σ|) := by
  refine (h.change (f.integrable_graph i')).mono (le_of_eq (congrArg _ (.trans ?_ (f.integral_graph (i'.sub i).abs.1))))
  simp [Curve.Point.graph, ← mul_sub, abs_mul, abs_of_nonneg (y.unit_nonneg _)]

variable {F G : Rules.Factor c.square} {Φ Ψ : L.Sub (ι ⊕ Unit)}

structure Basis (F G : Rules.Factor c.square) (α β θ : Z → ℝ) (η : ℝ) (Φ : L.Sub (ι ⊕ Unit)) : Prop where
  const : c.C Φ
  iso : GraphIso Φ ⊥ (Φ.map .fst) ⊥ ⊤
  onto : Nat.card ι - 2 * η ≤ joint c (Φ.map .fst ⊔ (F.K α).pow ι) ((G.K β).pow ι)
  van : ∃ φ M, IsOpenProfile φ ∧ φ ≤ θ ∧ mass φ = (1 - η) * mass θ ∧ Φ.map .fst ≤ M.pow ι ∧ M ≤ F.T (mass θ + mass α) ∧
    ∀ z z', Vanishes F G (Z.shift z α) (Z.shift z' β) (carry z z' φ) M

theorem Basis.cuts (h : Basis F G α β θ η Φ) (h' : Basis F G α β θ' η Ψ) (d : Disjoint F.sites G.sites) (n : Null c.square θ) (n' : Null c.square θ')
    (e : mass θ' = mass θ) (a : c.square.Diagonal η α) (b : IsOpenProfile β) (l : mass θ + mass α ≤ F.width) (l' : mass β ≤ G.width) (η1 : η ≤ 1)
    (card : Nat.card ι * (mass α * mass β) = F.width * G.width) (z z' : Z) : ∀ᶠ y : c.Point in c.generic,
    NearIso (ratio (c.tr z ((F.K α).pow ι) ⊔ y (c.tr z' ((G.K β).pow ι))) Φ Ψ) (2 * η) ∧
      HasDiv (y.graph (carry z z' (θ - θ'))) (ratio (c.tr z ((F.K α).pow ι) ⊔ y (c.tr z' ((G.K β).pow ι))) Φ Ψ) (Z.exp z * (η * (1 + 5 * mass θ))) := by
  have W := F.width_pos; have W' := G.width_pos; have μ := n.mass_nonneg; have ez := Z.exp_pos z
  have a₁ : c.Alg ((F.K α).pow ι) := Class.pow _ (F.alg_K α)
  have a₂ : c.Alg ((G.K β).pow ι) := Class.pow _ (G.alg_K β)
  have onto {θ} {Φ : L.Sub (ι ⊕ Unit)} (h : Basis F G α β θ η Φ) : ∀ᶠ y : c.Point in c.generic,
      Nat.card ι - 2 * η ≤ rk (Φ.map .fst ⊔ (c.tr z ((F.K α).pow ι) ⊔ y (c.tr z' ((G.K β).pow ι)))) := by
    have k : c.C (Φ.map .fst) := Class.map _ h.const
    have s := Class.sup _ (c.alg_of_const k) a₁
    refine (eventually_joint (c.alg_tr z s) (c.alg_tr z' a₂)).mono fun y j => h.onto.trans ?_
    rw [← joint_tr s a₂ z z', ← j.1, PHom.map_sup _ (c.alg_of_const k) a₁, sup_assoc]
    exact le_of_eq (congrArg (fun X => rk (X ⊔ _)) (c.tr_const k))
  have pα := (a.fin.isOpen.shift z).profile; have pβ := (b.shift z').profile
  let K := F.K (Z.shift z α) ⊓ F.T (mass θ + mass α)
  have oK : On F.sites K := by unfold K; member
  obtain ⟨bK, hK⟩ : Bdl K ∧ F.width * ht K ≤ Z.exp z * ((mass θ + η) * mass α) := by
    have s := a.fin.shift z
    refine (F.bundle_kernel_inf_truncation s.1 l).imp_right fun k => k.trans ?_
    rw [s.2, comass_shift, a.comass, mass_shift, add_sub_cancel_right, max_eq_left μ]
    linarith [mul_le_mul_of_nonneg_left a.E_le ez.le]
  have van {θ'} {Φ : L.Sub (ι ⊕ Unit)} (h : Basis F G α β θ' η Φ) (e : mass θ' = mass θ) : Φ.map .fst ≤ (F.T (mass θ + mass α)).pow ι ∧
      ∃ φ, IsOpenProfile φ ∧ φ ≤ θ' ∧ mass φ = (1 - η) * mass θ ∧ ∀ᶠ y in c.square.generic,
        excMod (y.1.graph (carry z z' φ)) (Φ.map .fst) ((K ⊔ G.van (c.square.graph y (Z.shift z' β))).pow ι) ≤ 0 := by
    obtain ⟨φ, M, o, le, m, sub, inT, v⟩ := h.van
    obtain ⟨B, bB, oB, inB, v⟩ := v z z'
    rw [e] at m inT
    refine ⟨sub.trans (pow_mono inT), φ, o, le, m, v.mono fun y v => ?_⟩
    have p := (isOpen_carry o z z').profile
    have r := y.2.regular p
    change excMod (Subtype.val (c.square.graph y _)) _ _ ≤ 0 at v
    rw [c.square_graph y p] at v
    refine (excMod_mono r.integrable r.nonneg (sub.trans (pow_mono ?_)) le_rfl).trans
      (excMod_pow_le r.integrable r.nonneg bK bB (G.neutral_van _).1 (On.mono oK d.subset_compl_right) oB (G.on_van _) v)
    rw [inf_sup_indep (On.indep (F.on_K _) oB d) (On.indep (F.on_T _) oB d)]
    exact le_inf inB (le_sup_of_le_left inT)
  obtain ⟨t, φ, o, le, m, v⟩ := van h rfl
  obtain ⟨t', φ', o', le', m', v'⟩ := van h' e
  filter_upwards [onto h, onto h', Curve.fine, eventually_comap.1 (v.and (v'.and G.val_K))] with y u u' f v
  obtain ⟨v, v', val⟩ := v ⟨y, f⟩ rfl
  have rY := G.rk_van (c.square.graph ⟨y, f⟩ (Z.shift z' β))
  have rK := F.rk_K pα
  rw [c.square.degree_graph ⟨y, f⟩ pβ, mass_shift, max_eq_left (sub_nonneg.2 l')] at rY
  rw [mass_shift, max_eq_left (by linarith)] at rK
  have tr (F : Rules.Factor c.square) {α} (p : IsProfile α) (z) : c.tr z ((F.K α).pow ι) = (F.K (Z.shift z α)).pow ι :=
    (PHom.map_pow _ (F.alg_K α)).trans (congrArg _ (F.tr_K p z))
  have eY : y ((G.K (Z.shift z' β)).pow ι) = (G.van (c.square.graph ⟨y, f⟩ (Z.shift z' β))).pow ι :=
    (PHom.map_pow y.emb.toPHom (val _ pβ).1).trans (congrArg _ (val _ pβ).2)
  rw [tr F a.thin.profile, tr G b.profile, eY, ← pow_sup] at u u' ⊢
  have oY := G.on_van (c.square.graph ⟨y, f⟩ (Z.shift z' β))
  have nY := G.neutral_van (c.square.graph ⟨y, f⟩ (Z.shift z' β))
  clear val eY
  generalize G.van (c.square.graph ⟨y, f⟩ (Z.shift z' β)) = Y at *
  replace rY : 1 - rk Y = mass β / G.width := by rw [eq_div_iff W'.ne']; linarith
  replace rK : 1 - rk (F.K (Z.shift z α)) = mass α / F.width := by rw [eq_div_iff W.ne']; linarith
  replace card : Nat.card ι * (mass α / F.width * (mass β / G.width)) = 1 := by field_simp; linarith
  have r : rk ((F.K (Z.shift z α) ⊔ Y).pow ι) = Nat.card ι - 1 := by rw [rk_pow, (On.indep (F.on_K _) oY d).rk_sup, rY, rK]; linarith
  refine ⟨nearIso_ratio h.iso h'.iso r u u', ?_⟩
  have dv {φ} (o : IsOpenProfile φ) : Motives.GaloisCurveConstruction.Divisible (y.graph (carry z z' φ)) := fun s p =>
    y.graph_smul s ▸ (f.regular ((isOpen_carry o z z').smul p).profile).imp fun _ h => h.2
  have deg {φ} (o : IsOpenProfile φ) : ∫ v, y.graph (carry z z' φ) v = Z.exp z * mass φ :=
    (f.integral_graph (isOpen_carry o z z').profile.2.1).trans (mass_carry z z')
  have same := (deg o).trans ((congrArg _ (m.trans m'.symm)).trans (deg o').symm)
  obtain ⟨bR, tw⟩ := twist_ratio (K := (F.K (Z.shift z α) ⊔ Y).pow ι) (K' := (K ⊔ Y).pow ι) (dv o) (dv o') same (Class.pow _ (Bdl.sup bK nY.1)) (c.C.neutral h.const)
    (c.C.neutral h'.const) (pow_mono (sup_le_sup_right inf_le_left _)) (by
      rw [inf_sup_indep (On.indep (F.on_K _) oY d) (On.indep (F.on_T _) oY d), pow_inf]
      exact le_inf inf_le_right (inf_le_left.trans ((sup_le t t').trans (pow_mono le_sup_left))))
  have H : HasDiv (y.graph (carry z z' (φ - φ'))) (ratio ((F.K (Z.shift z α) ⊔ Y).pow ι) Φ Ψ) (Z.exp z * (η * (1 + 3 * mass θ))) := by
    refine ⟨bR, f.integrable_graph (integrable_carry (o.profile.2.sub o'.profile.2) ..), _, _, dv o, dv o', same, ?_⟩
    have k₁ : ht ((K ⊔ Y).pow ι) ≤ Z.exp z * (mass θ + η) := by
      have := mass_nonneg b.profile
      grw [ht_pow (Bdl.sup bK nY.1), (On.indep oK oY d).ht_sup bK nY.1, nY.2, rY, (le_div_iff₀' W).2 hK]
      apply le_of_eq; linear_combination Z.exp z * (mass θ + η) * card
    have k₂ : 1 - 2 * η ≤ exc (Φ.map .fst) ((F.K (Z.shift z α) ⊔ Y).pow ι) := by rw [exc]; linarith
    rw [deg o, m] at tw
    simp only [Curve.Point.graph, carry_apply, Pi.sub_apply, mul_sub, sub_self, abs_zero, integral_zero]
    have : 0 ≤ Z.exp z * mass θ * η ^ 2 := by positivity
    linarith [mul_le_mul_of_nonneg_right k₂ (mul_nonneg ez.le (mul_nonneg (sub_nonneg.2 η1) μ))]
  refine (H.graph f (integrable_carry (o.profile.2.sub o'.profile.2) ..) (integrable_carry (n.integrable.sub n'.integrable) ..)).mono ?_
  have i := n.integrable.sub o.profile.2; have i' := n'.integrable.sub o'.profile.2
  have k : ∫ σ, |carry z z' (θ - θ') σ - carry z z' (φ - φ') σ| ≤ mass (carry z z' (θ - φ + (θ' - φ'))) :=
    integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (integrable_carry (i.add i') ..) (.of_forall fun σ => by
      simp only [carry_apply, ← mul_sub, abs_mul, abs_of_pos ez, Pi.sub_apply, Pi.add_apply]
      gcongr; rw [abs_le]; constructor <;> linarith [le (z * (σ * z'⁻¹)), le' (z * (σ * z'⁻¹))])
  rw [mass_carry, show mass (θ - φ + (θ' - φ')) = mass θ - mass φ + (mass θ' - mass φ') from
    (integral_add' i i').trans (congrArg₂ _ (integral_sub' n.integrable o.profile.2) (integral_sub' n'.integrable o'.profile.2)), m, m', e] at k
  linarith

variable (c) in
def consts : SubField L := ⟨c.C.toClass, c.closed_const, fun _ _ => c.const_perm.2⟩

theorem Null.eventually_basis (n : Null c.square θ) (rich : (consts c).Rich) (d : Disjoint F.sites G.sites) (l : mass θ + 1 ≤ F.width) (l' : comass θ + 1 ≤ G.width)
    (p : 0 < η) (η1 : η ≤ 1) {ψ₀} (o₀ : IsOpenProfile ψ₀) (l₀ : ψ₀ ≤ θ) : ∀ᶠ α in c.square.thin, ∀ᶠ β in c.square.thin, ∀ m : ℕ, m * (mass α * mass β) = F.width * G.width →
      ∃ Φ : L.Sub (Fin m ⊕ Unit), Φ.map .fst ≤ (G.Γ (F.K ψ₀)).pow _ ∧ Basis F G α β θ η Φ ∧ Basis G F β α (Z.adj θ) η Φ := by
  have W := mul_pos F.width_pos G.width_pos; have μ := n.mass_nonneg; have ν : 0 ≤ comass θ := by simpa using n.adj.mass_nonneg
  obtain ⟨φ, ψ₁, w₁, o₁, l₁, m₁⟩ := n.exists_within (sub_nonneg.2 η1) (sub_lt_self _ p)
  obtain ⟨χ, ψ₂, w₂, o₂, l₂, m₂⟩ := n.adj.exists_within (sub_nonneg.2 η1) (sub_lt_self _ p)
  obtain ⟨δ, ⟨v₁, v₂⟩, q⟩ := (((exists_vanishes c.square w₁ o₁).and (exists_vanishes c.square w₂ o₂)).and self_mem_nhdsWithin).exists
  filter_upwards [c.square.eventually_diagonal q, c.square.eventually_mass_le one_pos] with α a a1
  have a0 := a.mass_pos
  obtain ⟨ξ, ψ₃, w₃, o₃, l₃, m₃⟩ := n.exists_within (t := mass θ / (mass θ + η * mass α)) (by positivity) ((div_lt_one (by positivity)).2 (by simp [p, a0]))
  obtain ⟨δ', inj, q'⟩ := ((exists_injective c.square w₃ o₃).and self_mem_nhdsWithin).exists
  filter_upwards [c.square.eventually_diagonal q, c.square.eventually_diagonal q', c.square.eventually_mass_le one_pos] with β b b' b1 m card
  have b0 := b.mass_pos
  obtain ⟨ψ, o, ge, le, big⟩ := n.exists_above (((o₁.sup o₂.adj).sup o₃).sup o₀) (sup_le (sup_le (sup_le l₁ (by simpa using adj_mono l₂)) l₃) l₀)
    (ε := η * mass α * mass β / (mass θ + mass α)) (by positivity)
  obtain ⟨ge, ge₀⟩ := sup_le_iff.1 ge
  have k : mass θ + mass α ≤ F.width := by linarith
  have k' : comass θ + mass β ≤ G.width := by linarith
  have r := (n.le_V o le a0 b0).trans (F.rk_D d o k k').ge
  have cM : consts c ((polys F G ψ (mass θ + mass α) (comass θ + mass β)).pow (Fin m)) := Class.pow c.square.Const (by unfold polys; member)
  obtain ⟨N, cN, -, sub, one⟩ := rich.exists_between (t := 1) (Class.bot _) cM bot_le (by simp) (by
    rw [rk_pow, Nat.card_fin, polys]; exact le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_left r m.cast_nonneg]) W)
  obtain ⟨Φ, cΦ, iso⟩ := rich.exists_graphIso (Class.bot _) cN (Class.bot _) (Class.top (ι := Unit) _) bot_le bot_le (by simp [one])
  obtain rfl := iso.source
  have a₁ : c.Alg ((F.K α).pow (Fin m)) := Class.pow _ (F.alg_K α)
  have a₂ : c.Alg ((G.K β).pow (Fin m)) := Class.pow _ (G.alg_K β)
  have onto : Nat.card (Fin m) - 2 * η ≤ joint c (Φ.map .fst ⊔ (F.K α).pow _) ((G.K β).pow _) := by
    obtain ⟨y, ⟨⟨j, -⟩, dom⟩, f, h⟩ := (((eventually_joint (Class.sup _ (c.alg_of_const cN) a₁) a₂).and (c.eventually_dom (G.alg_K β))).and (Curve.fine.and
      (eventually_comap.1 (inj d a.thin.profile b'.thin (by linarith) o (le_sup_right.trans ge) k k')))).exists
    replace h : F.width * G.width * rk (polys F G ψ (mass θ + mass α) (comass θ + mass β) ⊓ (F.K α ⊔ y (G.K β))) ≤ η * mass α * mass β + η * mass α * mass β := by
      refine (h ⟨y, f⟩ rfl).trans (add_le_add (mul_le_mul_of_nonneg_right (max_le ?_ (by positivity)) b0.le) ((Square.V_le o ..).trans ?_))
      · have : mass θ - η * mass α ≤ mass ξ := by rw [m₃, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith [sq_nonneg (η * mass α)]
        linarith
      · refine le_trans (mul_le_mul (max_le (sub_le_self _ (Rules.mass_nonneg o.profile)) (by positivity)) (max_le (by linarith) (by positivity)) (by simp) (by positivity))
          (mul_div_cancel₀ (η * mass α * mass β) (by positivity : mass θ + mass α ≠ 0)).le
    have r₁ := F.rk_K a.thin.profile; have r₂ := G.rk_K b.thin.profile
    rw [max_eq_left (by linarith)] at r₁ r₂
    have s := rk_sup_add_inf (Φ.map .fst) ((F.K α ⊔ y (G.K β)).pow _)
    have i := rk_mono (inf_le_inf_right ((F.K α ⊔ y (G.K β)).pow _) sub)
    rw [rk_pow, Nat.card_fin, (On.indep (F.on_K α) (y.on (G.on_K β)) d).rk_sup, show rk (y (G.K β)) = _ from y.emb.rk_eq dom] at s
    rw [← pow_inf, rk_pow, Nat.card_fin] at i
    rw [← j, show y ((G.K β).pow (Fin m)) = (y (G.K β)).pow _ from PHom.map_pow y.emb.toPHom dom, sup_assoc, ← pow_sup, Nat.card_fin]
    have e₁ : m * ((1 - rk (F.K α)) * (1 - rk (G.K β))) = 1 := mul_left_cancel₀ W.ne' (by
      rw [show mass α = F.width * (1 - rk (F.K α)) by linarith, show mass β = G.width * (1 - rk (G.K β)) by linarith] at card; linarith)
    have e₂ : m * rk (polys F G ψ (mass θ + mass α) (comass θ + mass β) ⊓ (F.K α ⊔ y (G.K β))) ≤ 2 * η :=
      le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_left h m.cast_nonneg, congrArg (η * ·) card]) W
    linarith
  have th {α} (a : c.square.Diagonal δ α) (z) : Thin δ z (Z.shift z α) := by simpa using a.thin.shift z
  refine ⟨Φ, sub.trans (pow_mono (inf_le_left.trans (inf_le_left.trans (G.Γ_mono (F.K_anti o₀.profile o.profile ge₀))))),
    ⟨cΦ, iso, onto, φ, _, w₁.isOpen, (w₁.le o₁).trans l₁, m₁, sub, inf_le_left.trans inf_le_right, fun z z' =>
    v₁ d (th a z) (th b z') o ((le_sup_of_le_left le_sup_left).trans ge) _ _⟩, cΦ, iso, onto.trans (joint_swap a₁ a₂ cN).ge, χ, _, w₂.isOpen, (w₂.le o₂).trans l₂, m₂, sub,
    by rw [mass_adj]; exact inf_le_right, fun z z' => ?_⟩
  rw [← polys_swap d o]
  exact v₂ d.symm (th b z) (th a z') o.adj (by simpa using adj_mono ((le_sup_of_le_left le_sup_right).trans ge)) _ _

theorem Null.exists_eqn (n : Null c.square θ) (n' : Null c.square θ') (rich : (consts c).Rich) (e : mass θ' = mass θ) (e' : comass θ' = comass θ) (p : 0 < ε) :
    ∃ q : Eqn c, q.Cuts (θ - θ') ε ∧ q.swap.Cuts (Z.adj (θ - θ')) ε ∧ q.degree ≤ mass θ + 3 ∧ q.swap.degree ≤ comass θ + 3 := by
  have μ := n.mass_nonneg; have ν : 0 ≤ comass θ := by simpa using n.adj.mass_nonneg
  obtain ⟨η, η0, η1, small⟩ : ∃ η > 0, η ≤ 1 ∧ η * (2 + 5 * mass θ + 5 * comass θ) ≤ ε :=
    ⟨min 1 (ε / (2 + 5 * mass θ + 5 * comass θ)), by positivity, by simp, (le_div_iff₀ (by positivity)).1 (by simp)⟩
  have factor {w : ℝ} (p : 0 ≤ w) {S : Set Site} (s : S.Countable) : ∃ F : Rules.Factor c.square, w + 1 ≤ F.width ∧ F.width ≤ w + 2 ∧ Disjoint S F.sites :=
    (c.square.exists_factor_eq s ⌈w⌉₊.succ_pos).imp fun F h => by
      rw [h.1, Nat.cast_succ]; exact ⟨by linarith [Nat.le_ceil w], by linarith [Nat.ceil_lt_add_one p], h.2⟩
  have degree {F G : Rules.Factor c.square} {α β} {m : ℝ} (a : c.square.Diagonal η α) (b : IsProfile β) (l : mass β ≤ G.width) (m0 : 0 ≤ m)
      (card : m * (mass α * mass β) = F.width * G.width) : m * ((1 - rk (G.K β)) * ht (F.K α)) ≤ F.width + 1 := by
    have h := (F.bundle_kernel_inf_truncation a.fin le_rfl).2; have r := G.rk_K b; have a0 := a.mass_pos
    rw [F.T_width, inf_top_eq, a.comass] at h
    rw [max_eq_left (sub_nonneg.2 l)] at r
    grw [max_le (sub_le_self _ a0.le) F.width_pos.le, a.E_le, η1] at h
    refine le_of_mul_le_mul_left ?_ (mul_pos F.width_pos G.width_pos)
    calc _ = m * mass β * (F.width * ht (F.K α)) := by rw [show mass β = G.width * (1 - rk (G.K β)) by linarith]; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left h (mul_nonneg m0 (Rules.mass_nonneg b))).trans_eq (by rw [← card]; ring)
  obtain ⟨F, l, u, -⟩ := factor μ Set.countable_empty
  obtain ⟨G, l', u', d⟩ := factor ν F.countable
  have ev := (c.square.eventually_diagonal η0).and (c.square.eventually_mass_le one_pos)
  obtain ⟨α, ⟨i, ei⟩, ⟨a, a1⟩, h, h'⟩ := ((c.square.frequently_thin F.width_pos).and_eventually (ev.and ((n.eventually_basis rich d l l' η0 η1 .zero n.nonneg).and
    (n'.eventually_basis rich d (e ▸ l) (e' ▸ l') η0 η1 .zero n'.nonneg)))).exists
  obtain ⟨β, ⟨j, ej⟩, ⟨b, b1⟩, h, h'⟩ := ((c.square.frequently_thin G.width_pos).and_eventually (ev.and (h.and h'))).exists
  have card : ((i * j : ℕ) : ℝ) * (mass α * mass β) = F.width * G.width := by rw [← ei, ← ej]; push_cast; ring
  obtain ⟨Φ, -, s, t⟩ := h _ card
  obtain ⟨Ψ, -, s', t'⟩ := h' _ card
  have := mul_nonneg η0.le μ; have := mul_nonneg η0.le ν
  refine ⟨⟨i * j, F.K α, G.K β, On.indep (F.on_K α) (G.on_K β) d, Φ, Ψ, ⟨F.alg_K α, F.bundle_kernel_of_finite a.fin⟩, ⟨G.alg_K β, G.bundle_kernel_of_finite b.fin⟩, s.const, s'.const⟩,
    fun z z' => ?_, fun z z' => ?_, (degree a b.thin.profile (by linarith) (Nat.cast_nonneg _) card).trans (by linarith),
    (degree (F := G) (G := F) b a.thin.profile (by linarith) (Nat.cast_nonneg (i * j)) (by linarith)).trans (by linarith)⟩
  · exact (s.cuts s' d n n' e a b.fin.isOpen (by linarith) (by linarith) η1 (by rwa [Nat.card_fin]) z z').mono fun y h =>
      ⟨h.1.mono (by linarith), h.2.mono (mul_le_mul_of_nonneg_left (by linarith) (Z.exp_pos z).le)⟩
  · rw [show Z.adj (θ - θ') = Z.adj θ - Z.adj θ' from funext fun _ => mul_sub ..]
    exact (t.cuts t' d.symm n.adj n'.adj (by simpa) b a.fin.isOpen (by rw [mass_adj]; linarith) (by linarith) η1 (by rw [Nat.card_fin]; linarith) z z').mono fun y h =>
      ⟨h.1.mono (by linarith), h.2.mono (mul_le_mul_of_nonneg_left (by rw [mass_adj]; linarith) (Z.exp_pos z).le)⟩
end FormsAsCovers.Powers.Bands
