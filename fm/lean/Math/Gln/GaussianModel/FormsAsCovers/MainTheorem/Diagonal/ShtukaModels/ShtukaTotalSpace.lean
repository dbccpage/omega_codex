import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ShtukaModels.FibredCompositum
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ShtukaModels.SplitShtukaPoint
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Legs.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Legs.FibrePower
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.AlgebraicClosure.UltraproductOperators
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Base.Compositum
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.FibreSquare.GeneratedField
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.FibreSquare.ProductNumbers

noncomputable section

namespace FormsAsCovers.Summit

open Filter hiding map_inf map_top
open GaussianFoundations GaussianFoundations.Galois Maass Grand Topology FormsAsCovers.Powers FormsAsCovers.Powers.Shtuka FormsAsCovers.Summit.Diagonal.True FormsAsCovers.Summit.LegFunctions FormsAsCovers.Summit.Square
open GaussianFoundations.Laurent (Op OpHom Products UltraPower range_graph_iff)
open GaussianFoundations.Laurent.OpHom (ofFEmb)
open FormsAsCovers.Blur.Dense (legFunctions)
open FormsAsCovers.Cover.Model (Host host)
open GaussianTensorProducts.Product.Transfer (Leads free_of)
open scoped Grand.Volume

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 : Grand.Setting L n} {Λ : ℝ}

namespace Diagonal.True

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {σ : SitedFieldEmbedding (Sht (matrices L) n) Ω} {S S' : SubField Ω}

def KeepsHulls (σ : SitedFieldEmbedding (Sht (matrices L) n) Ω) (S : SubField Ω) : Prop := ∀ Λ > 0, ∀ (A : Lin.Sub _ Unit) C,
  S C → rawHull (legFunctions _ n) Λ ⊤ A ≤ exc ⊤ C + Λ * exc C (σ A)

theorem KeepsHulls.isApart (h : KeepsHulls σ S) : IsApart (Legs 𝓖) (ofFEmb σ) {a | S a.graph} := fun {z ω r} p rich t m => by
  have low : 1 - r ≤ rawHull (legFunctions _ n) ω⁻¹ ⊤ z.ker := le_rawHull fun C k => by
    obtain ⟨b, rfl⟩ := Volume.exists_range (Blur.True.ground 𝓖).k k
    have := (le_inv_mul_iff₀ p).2 (rich b)
    rw [Volume.exc_range_ker_eq_norm_mul]; simp [excess_eq_rank_sub_rank_inf₂] at this ⊢; linarith
  have := low.trans (h _ (inv_pos.2 p) _ t.range (Class.map _ m))
  rw [show σ z.ker = (ofFEmb σ z).ker by simp [Op.ker], Volume.exc_range_ker_eq_norm_mul] at this
  exact (le_inv_mul_iff₀ p).1 (by simp [excess_eq_rank_sub_rank_inf₂] at this ⊢; linarith)

theorem KeepsHulls.comap {Ω' : Lin} [Tensor Ω'] [Complete Ω'] {τ : SitedFieldEmbedding (Sht (matrices L) n) Ω'} (h : KeepsHulls σ S) (j : SitedFieldEmbedding Ω' Ω) (e : ∀ A : Lin.Sub _ Unit, j (τ A) = σ A) :
    KeepsHulls τ (S.preimage j) := fun Λ p A C m => (h Λ p A (j C) m).trans_eq (by rw [← e, Emb.excess_hom_eq]; simp [excess_eq_rank_sub_rank_inf₂ ⊤])

theorem toUltra_udiag (𝒰 : Ultrafilter ℕ) [Unbounded (𝒰 : Filter ℕ)] (a : Op Ω) : Closed.toUltra 𝒰 (ofFEmb (udiag 𝒰 Ω) a) = UltraPower.diag 𝒰 a :=
  (congrArg _ (Op.graph_inj.1 (by simp [Closed.graph_ultraproductOpHom, ulim_const_eq_ultrapowerDiagonal]))).trans (Closed.toUltra_ultraproductOpHom 𝒰 fun _ => a)

variable [Subsingleton (NumberField.InfinitePlace (Fld n))]

theorem hasValues (y : SitedFieldEmbedding (Sht (matrices L) (Graph.base n)) Ω) (e : ∀ X : Lin.Sub _ (Unit ⊕ Unit), legFunctions _ n X → y (toOne L n X) = σ X) :
    HasValues (Legs 𝓖) (ofFEmb σ) (.range (ofFEmb y)) := by
  obtain ⟨p, canon⟩ := Canonical.exists_isCanonical L n
  have : Unbounded (p.𝒲 : Filter ℕ) := ⟨id, p.le_atTop⟩
  obtain ⟨c, h⟩ := exists_shift_eq p.emb (udiag p.𝒲 _) fun _ _ _ => p.legs
  refine ⟨p.𝒲, _, _, (ofFEmb y).comp (ofFEmb (Cover.ClassField.shift L n c.1⁻¹)), (Closed.toUltra p.𝒲).comp (ofFEmb p.emb), Set.range_comp_subset_range (ofFEmb _) (ofFEmb y), fun a => ?_,
    IsApart.mono (IsApart.map (KeepsHulls.isApart (S := (udiag p.𝒲 _).range) fun Λ z A C m =>
      (le_rawHull_dense canon z.le (N' := ⊤) (Class.top _) (by simp) A).trans (by simpa using rawHull_le (N := ⊤) z.le m)) _)
        (Set.range_subset_iff.2 fun a => ⟨_, (range_graph_iff _).2 ⟨a, rfl⟩, toUltra_udiag ..⟩)⟩
  have m : legFunctions _ n (Variety.emb (Legs 𝓖) (Op (Sht (matrices L) n)) a).graph := (Blur.True.ground 𝓖).k.range_incl.le ((range_graph_iff _).2 ⟨a, rfl⟩)
  obtain ⟨b, k⟩ := (range_graph_iff (udiag p.𝒲 _) (y := ofFEmb p.emb (Variety.emb (Legs 𝓖) _ a))).1 ⟨_, trivial, (h m).symm.trans (Laurent.graph_ofFEmb ..).symm⟩
  have eq := (udiag p.𝒲 _).eq_iff.1 (((Laurent.graph_ofFEmb ..).symm.trans ((congrArg Op.graph k).trans (Laurent.graph_ofFEmb ..))).trans (h m))
  rw [OpHom.comp_apply, ← k, toUltra_udiag, UltraPower.map_diag]
  exact congrArg _ (Op.graph_inj.1 (by simp only [OpHom.comp_apply, Laurent.graph_ofFEmb y, Laurent.graph_ofFEmb σ, ← e _ m]; simp [eq]))

theorem keepsHulls_base {G : Total.Ground L n} (full : G.IsFull) : KeepsHulls G.x.emb (G.B.base L) := fun Λ z A C m => by
  obtain rfl | ne := eq_or_ne A ⊤
  · exact (rawHull_le z.le (Class.top _)).trans (by simpa using add_nonneg (exc_nonneg ⊤ C) (mul_nonneg z.le (exc_nonneg C ⊤)))
  refine le_trans ?_ (rawHull_le z.le m)
  obtain ⟨B, x, h⟩ := Canonical.exists_isExact L n
  obtain ⟨s, -⟩ := exists_stretches x
  obtain ⟨p, ⟨same, spec⟩, canon⟩ := h.exists_canonical s
  let y := Points.rankOne L n B
  let H : Points.Ground L n := ⟨B.Field L, (Kbar L).powConst B.𝒰, (Kbar L).powScaling B.𝒰, ⟨_, .id _, fun _ => rfl⟩, y.emb, y.emb_const, y.emb_flow⟩
  have l := (above_toPoint s (H.generic p).emb same spec (sys ⊤ A) Λ.log).trans (full.le ..)
  simp only [Shtuka.above, Real.exp_log z, Count.sysMap_sys, Sys.hull_sys, Emb.excess_hom_eq, div_le_div_iff_of_pos_right z,
    div_le_div_iff_of_pos_right ((exc_nonneg ⊤ A).lt_of_ne' (by simpa [excess_eq_zero₂]))] at l
  simpa using (rawHull_tower (G := H) canon z.le (Class.top _) A 1 0).ge.trans l

omit [Subsingleton (NumberField.InfinitePlace (Fld n))] in
theorem KeepsHulls.copies {B : Base} {σ : SitedFieldEmbedding (Sht (matrices L) n) (B.Field L)} (h : KeepsHulls σ (B.base L)) {i j : Fin 2} (ne : j ≠ i) :
    KeepsHulls ((((copies L B 1).hom i).emb L).comp σ) (((copies L B 1).hom j).emb L).range := by
  rintro Λ z A _ ⟨Z, -, rfl⟩
  obtain ⟨X, _, e⟩ := exists_ultralimit_eq (σ A)
  rw [SitedFieldEmbedding.comp_apply]
  refine le_of_forall_gt_imp_ge_of_dense fun c lt => ?_
  have lim (𝒰 : Ultrafilter ℕ) (Z X : ℕ → (Kbar L).lin.Sub Unit) :=
    (tendsto_exc_ultralimit 𝒰 (fun _ => ⊤) Z).add ((tendsto_exc_ultralimit 𝒰 Z X).const_mul Λ)
  simp only [ulim_const_eq_ultrapowerDiagonal, show ∀ 𝒰 : Ultrafilter ℕ, udiag 𝒰 (Kbar L).lin (⊤ : Lin.Sub _ Unit) = ⊤ by simp] at lim
  have fubini (P : ℕ → ℕ → Prop) : (∀ᶠ m : ℕ in (Square.copies L B 1).C.𝒰, P m.unpair.1 m.unpair.2) ↔
      ∀ᶠ ω : ℝ → ℕ in (exists_sections B.𝒰 B.ξ).choose, ∀ᶠ i in B.𝒰, P (ω (B.ξ i)) i := by with_unfolding_all exact eventually_times (B := B) (C := B) P
  have one (X : ℕ → (Kbar L).lin.Sub Unit) : ((Square.copies L B 1).hom 0).emb L (ulim B.𝒰 X) = ulim (ι := Unit) (Square.copies L B 1).C.𝒰 (X ·.unpair.1) := by
    rw [Base.Hom.emb_ultralimit₂]; with_unfolding_all rfl
  have two (X : ℕ → (Kbar L).lin.Sub Unit) : ((Square.copies L B 1).hom 1).emb L (ulim B.𝒰 X) = ulim (ι := Unit) (Square.copies L B 1).C.𝒰 (X ·.unpair.2) := by
    rw [Base.Hom.emb_ultralimit₂]; with_unfolding_all rfl
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : i = 1 ∧ j = 0 ∨ i = 0 ∧ j = 1 := by omega
  · obtain ⟨Z, _, rfl⟩ := exists_ultralimit_eq Z
    rw [← e, one, two] at lt
    obtain ⟨ω, le⟩ := ((fubini fun j i => exc ⊤ (Z j) + Λ * exc (Z j) (X i) ≤ c).1
      ((lim (Square.copies L B 1).C.𝒰 (Z ·.unpair.1) (X ·.unpair.2)).eventually_le_const lt)).exists
    exact (h Λ z A _ (B.base_iff.2 ⟨(Z <| ω ·), rfl⟩)).trans (by rw [← e]; exact le_of_tendsto (lim B.𝒰 (Z <| ω <| B.ξ ·) X) le)
  obtain ⟨T, few, o, on⟩ := Site.exists_large ((eventually_on Z).and (eventually_countable_forall.2 (eventually_on <| X ·)))
  obtain ⟨W, sub, -, inf⟩ := Set.Infinite.exists_subset_countable_infinite (s := Tᶜ) fun f => Set.not_countable_univ (Set.union_compl_self T ▸ few.union f.countable)
  obtain ⟨Y, -, dom⟩ := Tuples.exists_dominates Products.out.packings (B.base L).incl o few inf (Set.subset_compl_iff_disjoint_left.1 sub)
  obtain ⟨⟨V, v⟩, Z, _, rfl⟩ := And.intro (B.base_iff.1 (SubField.incl_mem _ Y)) (exists_ultralimit_eq Z)
  obtain ⟨b, lt, small⟩ := exists_between lt
  rw [← e, one, two] at lt
  refine (h Λ z A _ (SubField.incl_mem _ Y)).trans (le_of_not_gt fun big => ?_)
  rw [← v, ← e] at big
  obtain ⟨ω, k⟩ := ((fubini fun j i => exc ⊤ (Z i) + Λ * exc (Z i) (X j) ≤ b ∧ c ≤ exc ⊤ (V (B.ξ j)) + Λ * exc (V (B.ξ j)) (X j) ∧ B.ξ j = B.ξ i).1
    (((lim (Square.copies L B 1).C.𝒰 (Z ·.unpair.2) (X ·.unpair.1)).eventually_le_const lt).and
      (by with_unfolding_all exact ((Square.fst (.id B)).tendsto.eventually ((lim B.𝒰 (V <| B.ξ ·) X).eventually_const_le big)).and (Square.fst (.id B)).same))).exists
  have one := le_of_tendsto (lim B.𝒰 Z (X <| ω <| B.ξ ·)) (k.mono fun _ k => k.1)
  have two := ge_of_tendsto (lim B.𝒰 (V <| B.ξ ·) (X <| ω <| B.ξ ·)) (k.mono fun _ k => by simpa only [k.2.2] using k.2.1)
  obtain ⟨U, -, u⟩ := (SubField.range_incl _).ge (B.base_iff.2 ⟨(X <| ω ·), rfl⟩)
  have le := dom.le (C := U) ((B.base L).incl.on_iff.1 ⟨T, Set.subset_compl_comm.1 sub, few, fun g fix => by
    have (i : ℕ) : perm g (X i) = X i := let ⟨_, s, _, h⟩ := on i; h g (fix · <| s ·)
    rw [u, ← ultralimit_perm]; simp only [this]⟩)
  rw [v, ← u, Emb.excess_hom_eq] at two; rw [← u] at one
  simp only [excess_eq_rank_sub_rank_inf₂, top_inf_eq, Emb.rk_eq, dom.rk_eq] at one two; nlinarith

omit [Subsingleton (NumberField.InfinitePlace (Fld n))] in
theorem leads_of_factor {J J' : Type} [Fintype J] [DecidableEq J] [Fintype J'] [DecidableEq J'] {𝓕 : J → Factor} {g : J' → J} {N k : ℕ} {Y : Numbers _ N} {Z : Numbers _ 2}
    (h : Covers Y Z (expMap 𝓕 g)) (e : N = 2 + k) (R : ∀ j, (𝓕 j).Ruler) (b)
    (pos : 0 < Y.num (Chow.map (.single (fun j => (𝓕 j).E) (g b)) (.of (R (g b)).Q) ^ 2 * (∑ j, Chow.map (.single (fun j => (𝓕 j).E) j) (.of (R j).Q)) ^ k)) :
    Leads Z Y (expMap 𝓕 g) := h.leads e (.sum (s := .univ) fun j => (free_of (R j).polytope).map (.single (fun j => (𝓕 j).E) j))
  (z := Chow.map (.single (fun b => (𝓕 (g b)).E) b) (.of (R (g b)).Q) ^ 2) <| by
    rw [map_pow, Square.map_map, show (expMap 𝓕 g).comp _ = .single (fun j => (𝓕 j).E) (g b) from AddMonoidHom.ext (expMap_single b)]; exact pos.ne'

end Diagonal.True

namespace Total.Core.IsFull

variable {𝓗 : Grand.Setting L (Graph.base n)} {S : Surface L n} {T : Core 𝓖 𝓗 S} (full : T.IsFull)

abbrev _root_.FormsAsCovers.Summit.Total.Core.wide (T : Core 𝓖 𝓗 S) : SubField T.source.Ω := (T.ground.B.base L).preimage (Cover.Model.host T.ground.x T.ground.y).incl

theorem wide_flow {ι : Type} [Finite ι] {X : Lin.Sub _ ι} {t : ℝ} (p : 0 < t) (m : T.wide X) : T.wide (T.source.φ.emb t X) :=
  (Host.incl_scale ..).symm.subst (motive := (T.ground.B.base L ·)) ((T.ground.B.baseFlow L).emb_mem p m)

theorem generated : ⨆ j, (full.source.𝓚.emb j).range = ⊤ := top_unique fun _ _ A _ => (SubField.preimage_image full.host.incl).le <|
  (iSup_le fun j => (SitedFieldEmbedding.range_le _).2 fun _ _ X => ⟨_, le_iSup (fun j => (full.source.𝓚.emb j).range) j (SitedFieldEmbedding.range_self _ X), full.has.incl_emb j X⟩ :
    full.host.field ≤ (⨆ j, (full.source.𝓚.emb j).range).image full.host.incl) (SubField.incl_mem _ A)

theorem le_wide : full.hom.emb.range ≤ T.wide := (SitedFieldEmbedding.range_le _).2 fun _ _ A => (SubField.incl_inclusion full.compositum_field_le A).symm.subst (motive := (T.ground.B.base L ·)) <|
  (iSup_le fun j => (SitedFieldEmbedding.range_le _).2 fun _ _ X => match j with | none => T.ground.B.square_mem (𝓜 := S.moderate) (𝓣 := S.two) X | some _ => full.ground.mem X : full.host.field ≤ T.ground.B.base L)
    (SubField.incl_mem _ A)

include full in
theorem wide_sup : T.wide ⊔ (T.source.𝓚.emb (some true)).range = ⊤ := top_unique fun _ _ A _ => Cover.Model.mem_of_gen (fun _ _ q => by
  rw [show Cover.Model.gen _ _ q = T.source.𝓚.emb (some true) q.1 ⊓ Cover.Model.gen T.ground.x T.ground.y (⊤, q.2) from Host.ext _ (by
    rw [GaussianFoundations.Hom.map_inf, incl_emb full]; simp [Cover.Model.meet, inf_assoc, -SitedFieldEmbedding.ultralimit_apply]; rfl)]
  refine Class.inf _ (le_sup_right (α := SubField _) (SitedFieldEmbedding.range_self _ _)) (le_sup_left (α := SubField _) (SubField.preimage_apply.2 ?_))
  rw [Cover.Model.incl_gen, Cover.Model.meet, show T.ground.x.emb ⊤ = ⊤ by simp, top_inf_eq]
  exact Class.inf _ (full.ground.mem _) (Class.inf _ (T.ground.B.base_iff.2 ⟨fun _ => q.2.2.1, ulim_const_eq_ultrapowerDiagonal ..⟩)
    (T.ground.B.base_iff.2 ⟨((Kbar L).flow · q.2.2.2), (SitedFieldEmbedding.ultralimit_apply ..).symm⟩))) A

theorem lower_le (b : Option Unit) : (T.source.𝓚.emb (lower b)).range ≤ full.hom.emb.range := (SitedFieldEmbedding.range_le _).2 fun _ _ X => ⟨_, trivial, full.link.same b X⟩

variable [Subsingleton (NumberField.InfinitePlace (Fld n))]

def fibres : T.source.Fibres 𝓖 Unit where
  two := T.rank
  base := full.source
  hom := full.hom
  generated := full.generated
  lead := by
    have := T.rank
    obtain ⟨N, h⟩ := exists_legs (g := id) full T.source.𝓚 (incl_emb full · ·) none
    exact leads_of_factor full.covers (by omega) T.source.R none <| lead_pos T.source.𝓚 T.source.𝓢 T.source.dim (i := none) (k := 2 * frank n - 2) two_pos
      (by change _ = 2 + _; omega) <| Compositum.hasBase h _ <| by
        rw [show Finset.univ.erase (none : Option Bool) = {some true, some false} by decide, Nat.cast_sub (by omega)]
        simp [Period.Over.factors, show frank (Graph.base n) = 1 from rfl]; linarith
  index := .punit (some true)
  emb _ := T.source.𝓚.emb (some true)
  eq _ := rfl
  lower | none, _ => full.lower_le none | some false, _ => full.lower_le (some ()) | some true, h => (h ⟨(), rfl⟩).elim
  wide := T.wide
  le := full.le_wide
  flow _ _ := Host.ext _ (by simp [hom, link, Host.flow])
  stable p _ := wide_flow p
  top := by rw [iSup_const, full.wide_sup]
  const _ := fun _ _ _ ⟨C, _, e⟩ => let ⟨X, _, k⟩ := (SubField.range_incl (legFunctions _ n)).ge (Blur.Dense.consts_le (SitedFieldEmbedding.range_self (Sht.const _ n) C))
    ⟨X, trivial, (congrArg (T.source.𝓚.emb (some true) ·) k).trans (Host.ext _ ((incl_emb full _ _).trans ((T.ground.x.emb_const C).trans (by rw [← e, Host.incl_const]))))⟩
  legs _ := (SitedFieldEmbedding.range_le _).2 fun _ _ X => full.lower_le (some ()) ⟨_, trivial, T.emb_toOne (SubField.incl_mem _ X)⟩
  values _ := let ⟨U, K, _, j, p, s, h⟩ := hasValues (𝓖 := 𝓖) _ fun _ => T.emb_toOne; ⟨U, K, _, j, p, s.trans (range_mono (full.lower_le (some ()))), h⟩
  apart _ := ⟨_, le_rfl, by simp, ((keepsHulls_base full.ground).comap _ (incl_emb full (some true))).isApart⟩

variable {N : ℕ} (e : N = 2 + (1 + 1) * (2 * frank n - 2))

omit [Subsingleton (NumberField.InfinitePlace (Fld n))] in
theorem same_wide (i j : Fin 2) {ι : Type} [Finite ι] {X : Lin.Sub _ ι} (m : T.wide X) : (linkSmall full i).σ X = (linkSmall full j).σ X :=
  Host.ext _ (by rw [incl_linkSmall, incl_linkSmall]; exact emb_same _ _ m)

def linkTwin : Link (𝓕 := kinds 𝓖 𝓗 S 1) (.at' 0 <| lower ·) full.source.𝓚 (Square.has full 1).compositum :=
  ⟨(linkSmall full 0).σ.comp full.link.σ, ((linkSmall full 0).const <| full.link.const ·), fun b _ _ X => (congrArg _ (full.link.same b X)).trans ((linkSmall full 0).same _ X)⟩

omit [Subsingleton (NumberField.InfinitePlace (Fld n))] in
theorem flow_linkSmall {ι : Type} [Finite ι] {i : Fin 2} (t) (X : Lin.Sub _ ι) : (linkSmall full i).σ (T.source.φ.emb t X) = (fibrePowerHost T.ground 1).flow.emb t ((linkSmall full i).σ X) :=
  Host.ext _ ((incl_linkSmall full i _).trans (((congrArg _ (Host.incl_scale ..)).trans (emb_flow ..)).trans ((Host.incl_scale ..).trans (congrArg _ (incl_linkSmall full i _))).symm))

omit [Subsingleton (NumberField.InfinitePlace (Fld n))] in
theorem flow_twin {ι : Type} [Finite ι] (t) (X : Lin.Sub _ ι) : full.linkTwin.σ (full.source.φ.emb t X) = (fibrePowerHost T.ground 1).flow.emb t (full.linkTwin.σ X) :=
  .trans (congrArg ((linkSmall full (0 : Fin 2)).σ ·) (Host.ext _ (by simp [link, Host.flow]))) (flow_linkSmall full t (full.link.σ X))

set_option maxHeartbeats 800000 in
def squareFibres : (small full e).Fibres 𝓖 (Fin 2) where
  two := T.rank
  base := full.source
  hom := { emb := full.linkTwin.σ
           exp := expMap (kinds 𝓖 𝓗 S 1) (.at' 0 <| lower ·)
           injective := Function.LeftInverse.injective (g := fun ψ j => ψ (.at' 0 (lower j))) fun ψ => funext <| by rintro (_ | _) <;> simp [expMap]
           const A := ⟨fun m => let ⟨C, k, a⟩ := ((homSmall full e 0).const A).1 m; ((full.hom.const C).1 k).imp fun _ => .imp_right fun b => (congrArg ((linkSmall full (0 : Fin 2)).σ ·) b).trans a,
             fun ⟨_, m, k⟩ => k ▸ full.linkTwin.const m⟩
           small := small_link full.linkTwin full.source.𝓢 _
           mono := mono_link full.linkTwin full.source.𝓢 _ }
  generated := full.generated
  lead := leads_of_factor (covers_link full.linkTwin full.source.𝓢 (small full e).𝓢 (fun t _ => full.flow_twin t) full.source.dim (small full e).dim two_pos (by omega))
    e (small full e).R (some ()) <| (lead_pos (Square.source full e).𝓚 (Square.source full e).𝓢 (Square.source full e).dim (i := .at' 0 (some false)) two_pos e
      ((expected full 1).hasBase rfl)).trans_eq (DFunLike.congr_fun (congrArg Numbers.num (numbers_small full e).symm) _)
  index := ⟨(.at' · (some true)), fun _ _ => congrArg Index.copy⟩
  emb i := (linkSmall full i).σ.comp (T.source.𝓚.emb (some true))
  eq i := congrArg (Sigma.mk 𝓖.factor) (SitedFieldEmbedding.ext fun _ _ X => ((linkSmall full i).same (some true) X).symm)
  lower j h := (SitedFieldEmbedding.range_le _).2 fun _ _ X => by
    obtain ⟨b, rfl⟩ : ∃ b, .at' 0 (lower b) = j := match j with
      | ⟨none, _⟩ => ⟨none, congrArg _ (funext nofun)⟩ | ⟨some false, _⟩ => ⟨some (), congrArg _ (funext nofun)⟩ | ⟨some true, c⟩ => (h ⟨c rfl, rfl⟩).elim
    exact ⟨_, trivial, full.linkTwin.same b X⟩
  wide := T.wide.image (linkSmall full 0).σ
  le := (SitedFieldEmbedding.range_le _).2 fun _ _ X => ⟨_, full.le_wide (SitedFieldEmbedding.range_self _ X), rfl⟩
  flow _ := full.flow_twin _
  stable p := by rintro _ ⟨X, m, rfl⟩; exact ⟨_, wide_flow p m, flow_linkSmall full _ X⟩
  top := by
    set G := T.wide.image (linkSmall full (0 : Fin 2)).σ ⊔ _
    have (i : Fin 2) : ⊤ ≤ G.preimage (linkSmall full i).σ := full.wide_sup.ge.trans <| sup_le (fun _ _ X m => le_sup_left (α := SubField _) ⟨X, m, full.same_wide _ _ m⟩) <|
      (SitedFieldEmbedding.range_le _).2 fun _ _ X => (le_sup_of_le_right (le_iSup_of_le i le_rfl) : _ ≤ G) (SitedFieldEmbedding.range_self _ X)
    exact top_unique fun _ _ A _ => (SubField.preimage_image (fibrePowerHost T.ground 1).incl).le <| (iSup_le fun i => (SitedFieldEmbedding.range_le _).2 fun _ _ X =>
      ⟨_, this i (X := X) trivial, incl_linkSmall full i X⟩ : (fibrePowerHost T.ground 1).field ≤ G.image (fibrePowerHost T.ground 1).incl) (SubField.incl_mem _ A)
  const i := fun _ _ A m => by
    obtain ⟨C, k, a⟩ := Square.exists_const full (.at' i (some true)) _ ((Host.consts_iff _).1 m)
    obtain ⟨X, _, b⟩ := (SubField.range_incl (legFunctions _ n)).ge (Blur.Dense.consts_le k)
    exact ⟨X, trivial, ((linkSmall full i).same (some true) _).trans (Host.ext _ (((Square.has full 1).incl_emb _ _).trans (b ▸ a)))⟩
  legs i := (SitedFieldEmbedding.range_le _).2 fun _ _ X => let ⟨Y, _, k⟩ := full.fibres.legs () (SitedFieldEmbedding.range_self _ X)
    ⟨Y, trivial, (full.same_wide 0 i (full.le_wide (SitedFieldEmbedding.range_self _ Y))).trans (congrArg _ k)⟩
  values i := let ⟨U, K, _, j, p, s, h⟩ := hasValues (𝓖 := 𝓖) (σ := (linkSmall full i).σ.comp (T.source.𝓚.emb (some true))) (full.linkTwin.σ.comp (full.source.𝓚.emb (some ())))
                fun X m => (full.same_wide 0 i (full.le_wide (SitedFieldEmbedding.range_self _ _))).trans (congrArg _ ((full.link.same (some ()) _).trans (T.emb_toOne m)))
    ⟨U, K, _, j, p, s.trans (range_mono ((SitedFieldEmbedding.range_le _).2 fun _ _ _ => SitedFieldEmbedding.range_self _ _)), h⟩
  apart i := ⟨(((copies L T.ground.B 1).hom (1 - i)).emb L).range.preimage (fibrePowerHost T.ground 1).incl,
    by rintro _ _ _ ⟨X, m, rfl⟩; exact ⟨_, trivial, (incl_linkSmall full (1 - i) X).symm.trans (congrArg _ (full.same_wide _ _ m))⟩,
    fun j h => (SitedFieldEmbedding.range_le _).2 fun _ _ X => by rw [show 1 - i = j by omega]; exact ⟨_, trivial, (incl_linkSmall full j _).symm⟩,
    (((keepsHulls_base full.ground).copies (i := i) (j := 1 - i) (by omega)).comap (τ := (linkSmall full i).σ.comp (T.source.𝓚.emb (some true))) (fibrePowerHost T.ground 1).incl fun A =>
      (incl_linkSmall full i _).trans (congrArg (((copies L T.ground.B 1).hom i).emb L ·) (incl_emb full (some true) A))).isApart⟩

end Total.Core.IsFull
end FormsAsCovers.Summit
