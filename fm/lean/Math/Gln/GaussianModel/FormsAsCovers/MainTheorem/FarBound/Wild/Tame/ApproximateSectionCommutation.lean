import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Tame.NullVectorImage

noncomputable section

namespace FormsAsCovers.Summit.Far.Tame

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology MulOpposite Model Model.Over Matrix Set _root_.FormsAsCovers.Summit.Near
open Submodule (span)
open Free (κ pad vec FreeAmbientModule rows)

local notation "I" => ℕ × ℕ × ℕ

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {𝕋 : EvenSiteBaseChange Y} {n : Deg H → ℕ} {R : Matrices Y.all 𝕋.base.C n}
  {a b c h u : Deg H} {r : ℝ} {pos : 0 < r} {σ : I → Y.Fn} {U : P → ℝ}

theorem limitMatrix_mulVec {K α β : Type} [OpField K] [Fintype β] (W : I → Matrix α β K) (v : I → β → K) :
    limitMatrix₂ W *ᵥ (fun j => lim (v · j)) = fun i => lim fun q => (W q *ᵥ v q) i := funext fun _ => by
  simp only [limitMatrix₂, mulVec, dotProduct, of_apply, ← map_mul, ← map_sum]; congr 1; ext; simp

def IsRatio (s : 𝕋.base.flat.Fn) (τ : I → Y.Ring) (p : I → List (Y.Ring × 𝕋.base.C)) : Prop := ∃ D Q x, X.Near D Q ∧ 𝕋.IsSlow Q x ∧ mk₃ x = s ∧
  Shares 𝕋.change.hom.toRingHom fun q => 𝕋.change.hom (Y.fn (τ q)) * x q - 𝕋.value (p q)

namespace Seed
variable (t : Seed R h pos) {q : I}

def Fresh (q : I) (b : Deg H) (s : Y.Ring) : Prop := Lies (range TestsBoundedBy.odd) s ∧ ∀ k i, Commute (ev (ev k)) ((R.act h b s *ᵥ t.ξ q) i)

def fresh (q : I) (b : Deg H) := span 𝕋.base.Cᵐᵒᵖ (t.pair q b '' {s | t.Fresh q b s})

def Sends (σ : I → Y.Fn) (b : Deg H) (v : FreeAmbientModule 𝕋.base pos) (w : Fin (n b) → 𝕋.base.flat.C) : Prop :=
  ∃ U Q z, X.Near U Q ∧ (∀ q, z q ∈ span 𝕋.base.Cᵐᵒᵖ (ev '' (od '' pad 𝕋.base Q q))) ∧ vec _ pos z = v ∧ ∃ x : I → _, (∀ q, x q ∈ t.fresh q b) ∧
    Shares (ev.comp (od.comp 𝕋.change.hom.toRingHom)) (fun q => ev (od (𝕋.change.hom (σ q))) * z q - (x q).1) ∧ (fun i => lim (x · |>.2 i)) = w

def rel (σ : I → Y.Fn) (b : Deg H) : Submodule 𝕋.base.flat.Cᵐᵒᵖ (FreeAmbientModule 𝕋.base pos × (Fin (n b) → 𝕋.base.flat.C)) where
  carrier := {x | t.Sends σ b x.1 x.2}
  zero_mem' := ⟨0, _, 0, .zero, fun _ => zero_mem _, map_zero _, 0, fun _ => zero_mem _, Shares.zero.dvd (by simp), funext fun _ => map_zero lim⟩
  add_mem' := by
    rintro ⟨_, _⟩ ⟨_, _⟩ ⟨U, Q, z, h, m, rfl, x, g, s, rfl⟩ ⟨V, R, z', k, n, rfl, x', g', s', rfl⟩
    have mono {Q R} (l : Q ≤ R) (q) : span 𝕋.base.Cᵐᵒᵖ (ev '' (od '' pad 𝕋.base Q q)) ≤ span _ (ev '' (od '' pad 𝕋.base R q)) :=
      Submodule.span_mono (image_mono (image_mono (image_mono ((𝕋.base.variety _).pad_mono (l _)))))
    exact ⟨_, _, z + z', h.sup k, fun q => add_mem (mono le_sup_left q (m q)) (mono le_sup_right q (n q)), map_add .., x + x', fun q => add_mem (g q) (g' q),
      (s.add s').dvd fun q => dvd_of_eq (by simp only [Pi.add_apply, Prod.fst_add, mul_add, add_sub_add_comm]), funext fun _ => map_add lim ..⟩
  smul_mem' := by
    rintro c ⟨_, _⟩ ⟨U, Q, z, h, m, rfl, x, g, s, rfl⟩
    obtain ⟨c, rfl⟩ := (op_surjective.comp (mk₃_surjective (R := 𝕋.base.C))) c
    exact ⟨U, Q, _, h, fun q => Submodule.smul_mem _ (op (regroup⁻¹ • c q)) (m q), (Free.op_vec ..).symm, _, fun q => Submodule.smul_mem _ (op (regroup⁻¹ • c q)) (g q),
      s.dvd fun q => ⟨emb _ _ (regroup⁻¹ • c q), by rw [sub_mul, mul_assoc]; rfl⟩,
      funext fun i => (map_mul lim (x · |>.2 i) (regroup⁻¹ • c ·)).trans (congrArg _ (eq_inv_smul_iff.1 (smul_mk₃ ..).symm))⟩

theorem combine_mem {x p} (m : ∀ u ∈ p, u.1 ∈ Y.all.sec ↑(c - b)) (k : x ∈ t.fresh q b) : (ev (ev (𝕋.value p)) * x.1, combine (R.act b c) p *ᵥ x.2) ∈ t.graph q c := by
  induction p with
  | nil => simp [EvenSiteBaseChange.value, combine, Prod.mk_zero_zero]
  | cons u p ih =>
    obtain ⟨m, rest⟩ := List.forall_mem_cons.1 m
    simp only [EvenSiteBaseChange.value, combine, List.map_cons, List.sum_cons, map_add, add_mul, add_mulVec, ← Prod.mk_add_mk]
    refine add_mem ((Submodule.span_le (p := (t.graph q c).comap ((lmul _ _).prodMap (Mx.lin _)))).2 ?_ k) (ih rest)
    rintro _ ⟨⟨s, n⟩, ⟨o, comm⟩, rfl⟩
    refine (congrArg (· ∈ t.graph q c) (Prod.ext ?_ ?_)).mpr ((t.graph q c).smul_mem (op (ev (ev u.2))) (Submodule.subset_span ⟨⟨_, Y.all.mul_mem_sub n (toEven_mem m)⟩, rfl⟩))
    · have := ((lies_ev (emb _ 𝕋.base.Fn u.2)).apart (𝕋.change.hom.lies_iff.2 (UltraPower.lies_mk late (Lies.apply o))) disjoint_halves).commute.map ev
      change _ * _ = _ * emb 𝕋.base.C 𝕋.base.Fn (ev (ev u.2))
      simp only [map_mul, fn_toEven, map_ev]; exact this.right_comm _
    · exact (EvenSiteBaseChange.op_smul_mulVec _ (comm _)).trans (congrArg _ (act_act R n (toEven_mem m) _))

variable {t}

theorem sub_mem_nulls {s τ p v w w'} (ratio : IsRatio (𝕋 := 𝕋) s τ p) (sec : ∀ᶠ q in tripleUltrafilter, τ q ∈ Y.all.sec ↑(c - b) ∧ ∀ u ∈ p q, u.1 ∈ Y.all.sec ↑(c - a))
    (k : (v, w) ∈ t.rel σ a) (k' : (s • v, w') ∈ t.rel σ b) :
    limitMatrix₂ (fun q => R.act b c (Y.toEven (τ q))) *ᵥ w' - limitMatrix₂ (fun q => combine (R.act a c) (p q)) *ᵥ w ∈ t.nulls c := by
  obtain ⟨D, Q, x, near, slow, rfl, shares⟩ := ratio
  obtain ⟨⟨U, R, z, u, m, rfl, g, mem, r, rfl⟩, V, R', z', u', m', e, g', mem', r', rfl⟩ := And.intro k k'
  rw [limitMatrix_mulVec _ (g' · |>.2), limitMatrix_mulVec _ (g · |>.2)]
  have comm (a b : 𝕋.base.Fn) := (commute_evenEmbedding_oddEmbedding a b).map ev
  have odd {y} (z : I → 𝕋.base.Fn) (s : Shares (ev.comp (od.comp 𝕋.change.hom.toRingHom)) y) : Shares (ev.comp 𝕋.change.hom.toRingHom) ((ev <| ev <| z ·) * y) :=
    (s.mul fun _ _ => comm ..).mono fun y => ⟨od y, congrArg ev (map_oddEmbedding 𝕋.change.hom y)⟩
  refine Submodule.mem_iSup_of_mem ⟨_, sec.mono fun q h => sub_mem (t.combine_mem (p := [(τ q, 1)]) (List.forall_mem_singleton.2 h.1) (mem' q)) (t.combine_mem h.2 (mem q)),
    (slow.isOldNull near u u' m m' e).congr (fun q => ev (Y.fn (τ q)) * od (σ q)) ?_⟩
    (Submodule.subset_span (funext fun i => (map_sub lim ..).symm.trans (congrArg lim (funext fun q => by simp [combine]))))
  refine (((odd (𝕋.value <| p ·) r).sub (odd (𝕋.change.hom <| Y.fn <| τ ·) r')).add ((((shares.map ev).map ev).mono fun y =>
    ⟨ev y, congrArg ev (map_ev 𝕋.change.hom y)⟩).dvd fun q => dvd_mul_right _ (ev (od (𝕋.change.hom (σ q))) * z q))).dvd fun q => dvd_of_eq ?_
  have : 𝕋.value [(τ q, 1)] = 𝕋.change.hom (Y.fn (τ q)) := by simp [EvenSiteBaseChange.value]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Prod.fst_sub, this, map_sub, map_mul, map_ev, map_oddEmbedding, mul_sub, sub_mul, mul_assoc, (comm (x q) _).left_comm]
  abel

theorem exists_map {V : Submodule 𝕋.base.flat.Cᵐᵒᵖ (FreeAmbientModule 𝕋.base pos)} [IsLat 𝕋.base.flat.C V] (all : ∀ v ∈ V, ∃ w, (v, w) ∈ t.rel σ b) :
    ∃ φ : V →ₗ[𝕋.base.flat.Cᵐᵒᵖ] _, ∀ v, (v.1, φ v) ∈ t.rel σ b := by
  obtain ⟨m, l⟩ := ENNReal.exists_nat_gt (Rk.ne_top (⊤ : Submodule 𝕋.base.flat.Cᵐᵒᵖ V) ⊥)
  obtain ⟨i, p, e⟩ := IsLat.exists_split (A := 𝕋.base.flat.C) (M := V) (N := Fin m → 𝕋.base.flat.C) (by simpa using l.le)
  choose w k using fun j => all _ (p (Pi.single j 1)).2
  refine ⟨Free.comb w ∘ₗ i, fun v => (congrArg (· ∈ t.rel σ b) (Prod.ext ?_ ?_)).mp (sum_mem (t := .univ) fun j _ => (t.rel σ b).smul_mem (op (i v j)) (k j))⟩
  · have : ∑ j, op (i v j) • Pi.single j 1 = i v := by ext; simp [Pi.single_apply]
    simpa only [Prod.fst_sum, map_sum, map_smul, e] using! congr(V.subtype (p $this))
  · rw [Prod.snd_sum]; rfl

end Seed

end FormsAsCovers.Summit.Far.Tame
