import Gln.GaussianModel.FormsAsCovers.Bounds.FlatModules.Defs

noncomputable section
namespace FormsAsCovers.Bound.Flat
open RamanujanBound Submodule

variable {Λ ι : Type} [Ring Λ] {V V' : Values} {Z : Set Λ} {a : Λ}

namespace Mod
variable (W : Mod Λ V) {A B Q : Mod Λ V}

section
variable {K K' : Submodule V.R W.M}

theorem dim_ne (K : Submodule V.R W.M) : moduleLength V.R K ≠ ⊤ := ne_top_of_le_ne_top W.finite (moduleLength_submodule_le K)
theorem dim_nonneg (K) : 0 ≤ W.dim K := ENNReal.toReal_nonneg
theorem len_nonneg : 0 ≤ W.len := ENNReal.toReal_nonneg
theorem dim_mono (h : K ≤ K') : W.dim K ≤ W.dim K' := ENNReal.toReal_mono (W.dim_ne _) (moduleLength_mono h)
@[simp] theorem dim_top : W.dim ⊤ = W.len := by simp [dim, len]
@[simp] theorem dim_bot : W.dim ⊥ = 0 := by simp [dim]
theorem dim_le (K) : W.dim K ≤ W.len := W.dim_top ▸ W.dim_mono le_top

theorem module_length_comap_subtype (K K' : Submodule V.R W.M) : moduleLength V.R (K'.comap K.subtype) = moduleLength V.R ↥(K ⊓ K') := by
  rw [← map_comap_subtype]; exact moduleLength_congr (equivSubtypeMap _ _)

theorem module_length_map {N : Type} [AddCommGroup N] [Module V.R N] (f : W.M →ₗ[V.R] N) (K) :
    (moduleLength V.R (K.map f)).toReal = W.dim K - W.dim (K ⊓ f.ker) := by
  have := moduleLength_eq_ker_add_range (f ∘ₗ K.subtype)
  rw [LinearMap.ker_comp, module_length_comap_subtype, LinearMap.range_comp, range_subtype] at this
  rw [dim, this, ENNReal.toReal_add (W.dim_ne _) (ne_top_of_le_ne_top (W.dim_ne K) (moduleLength_map_le ..)), dim]; ring

theorem dim_map (f : A.M →ₗ[V.R] B.M) (K) : B.dim (K.map f) = A.dim K - A.dim (K ⊓ f.ker) := A.module_length_map f K

theorem dim_sup (K K') : W.dim (K ⊔ K') = W.dim K + W.dim K' - W.dim (K ⊓ K') := by
  have a := W.module_length_map K'.mkQ K
  have b := W.module_length_map K'.mkQ (K ⊔ K')
  rw [Submodule.map_sup, mkQ_map_self, sup_bot_eq, ker_mkQ, inf_of_le_right le_sup_right] at b
  rw [ker_mkQ] at a; linarith

theorem shrink (f : Module.End V.R W.M) {S T} (le : K ≤ K') (h : K.map f ≤ S) (k : T ≤ S ⊔ K'.map f) :
    W.dim T - W.dim S ≤ W.dim K' - W.dim K := by
  linarith [W.dim_mono k, W.dim_sup S (K'.map f), W.dim_mono (le_inf h (map_mono le)), dim_map f K, dim_map f K',
    W.dim_mono (inf_le_inf_right f.ker le)]

end

abbrev im (a : Λ) : Submodule V.R W.M := LinearMap.range (W.act a)

theorem im_mul (a b) : W.im (a * b) = (W.im b).map (W.act a) := by rw [im, map_mul]; exact LinearMap.range_comp ..

theorem im_le {a b : Λ} (h : a ∣ b) : W.im b ≤ W.im a := by obtain ⟨c, rfl⟩ := h; rw [im_mul]; exact LinearMap.map_le_range

theorem corank_nonneg (a) : 0 ≤ W.corank a := sub_nonneg.2 (W.dim_le _)
theorem corank_le (a) : W.corank a ≤ W.len := sub_le_self _ (W.dim_nonneg _)
theorem corank_of_zero (h : W.act a = 0) : W.corank a = W.len := by simp [corank, h]
@[simp] theorem corank_zero : W.corank 0 = W.len := W.corank_of_zero (map_zero _)
@[simp] theorem im_one : W.im 1 = ⊤ := by simp [im, Module.End.one_eq_id]
@[simp] theorem corank_one : W.corank 1 = 0 := by rw [corank, ← im, im_one, dim_top, sub_self]

theorem corank_eq_ker (a) : W.corank a = W.dim (W.act a).ker := by
  have := dim_map (W.act a) ⊤
  simp only [Submodule.map_top, dim_top, top_inf_eq] at this
  rw [corank, this]; ring

theorem corank_mono {a b : Λ} (h : a ∣ b) : W.corank a ≤ W.corank b := sub_le_sub_left (W.dim_mono (W.im_le h)) _

theorem corank_le_mul (a b) : W.corank b ≤ W.corank (a * b) := by
  simp only [corank_eq_ker, map_mul]; exact W.dim_mono (LinearMap.ker_le_ker_comp ..)

theorem frobenius (a b c) : W.corank (a * b * c) + W.corank b ≤ W.corank (a * b) + W.corank (b * c) := by
  have := W.shrink (W.act a) (W.im_le (dvd_mul_right b c)) (W.im_mul ..).ge ((W.im_mul a b).le.trans le_sup_right)
  simp only [corank, mul_assoc]; linarith

theorem corank_mul_le (a b) : W.corank (a * b) ≤ W.corank a + W.corank b := by simpa using W.frobenius a 1 b

theorem corank_pow_le (a) (n : ℕ) : W.corank (a ^ n) ≤ n * W.corank a := by
  induction n with
  | zero => simp
  | succ n h => rw [pow_succ]; push_cast; linarith [W.corank_mul_le (a ^ n) a]

theorem corank_of_onto (g : B.M →ₗ[V.R] Q.M) (s : Function.Surjective g) (c : ∀ a x, g (B.act a x) = Q.act a (g x)) (a) :
    Q.corank a = B.len - B.dim (g.ker ⊔ B.im a) := by
  have e : Q.im a = (B.im a).map g := by ext x; simp [s.exists, c]
  have t := dim_map g ⊤
  simp only [Submodule.map_top, LinearMap.range_eq_top.2 s, dim_top, top_inf_eq] at t
  rw [corank, ← im, e, dim_map, t, dim_sup, inf_comm]; ring

namespace Short

theorem len_eq (h : A.Short B Q) : B.len = A.len + Q.len := by
  obtain ⟨f, g, i, e, s, -⟩ := h
  rw [len, moduleLength_eq_add_of_exact e i s]; exact ENNReal.toReal_add A.finite Q.finite

theorem corank_le (h : A.Short B Q) (a) : B.corank a ≤ A.corank a + Q.corank a := by
  obtain ⟨f, g, i, e, s, cf, cg⟩ := h
  have d (K : Submodule V.R A.M) : B.dim (K.map f) = A.dim K := by simp [dim_map, LinearMap.ker_eq_bot.2 i]
  have l := B.dim_mono (show (A.im a).map f ≤ f.range ⊓ B.im a by rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨⟨_, rfl⟩, _, (cf ..).symm⟩)
  have t := d ⊤
  rw [Submodule.map_top, dim_top] at t
  rw [corank_of_onto g s cg, dim_sup, e.linearMap_ker_eq, corank, corank]; linarith [d (A.im a)]

theorem zero (h : A.Short B Q) (z : B.act a = 0) : A.act a = 0 ∧ Q.act a = 0 := by
  obtain ⟨f, g, i, -, s, cf, cg⟩ := h
  exact ⟨LinearMap.ext fun x => i (by simp [cf, z]), LinearMap.ext (s.forall.2 fun x => by simp [← cg, z])⟩

end Short

theorem Lies.of_zero {W : Mod Λ V'} (l : B.Lies Z) (h : ∀ a, B.act a = 0 → W.act a = 0) : W.Lies Z := fun z m =>
  (l z m).imp fun n e => by rw [← map_pow] at e ⊢; exact h _ e

theorem Subquotient.zero {W : Mod Λ V} (h : W.Subquotient B) (a) (z : B.act a = 0) : W.act a = 0 :=
  let ⟨_, _, _, p, q⟩ := h; (q.zero (p.zero z).1).2

def Stable (K : Submodule V.R W.M) : Prop := ∀ a, ∀ x ∈ K, W.act a x ∈ K

variable {W} {K K' K'' : Submodule V.R W.M}

theorem Stable.top : W.Stable ⊤ := fun _ _ _ => trivial
theorem Stable.bot : W.Stable ⊥ := by simp [Stable]
theorem Stable.map_le (h : W.Stable K) (a) : K.map (W.act a) ≤ K := map_le_iff_le_comap.2 (h a)
theorem Stable.inf (h : W.Stable K) (k : W.Stable K') : W.Stable (K ⊓ K') := fun a x m => ⟨h a x m.1, k a x m.2⟩

theorem Stable.sup (h : W.Stable K) (k : W.Stable K') : W.Stable (K ⊔ K') := fun a _ m =>
  map_le_iff_le_comap.1 ((Submodule.map_sup ..).trans_le (sup_le_sup (h.map_le a) (k.map_le a))) m

theorem act_comm {a b : Λ} (c : Commute a b) (x) : W.act a (W.act b x) = W.act b (W.act a x) := LinearMap.congr_fun (c.map W.act) x

theorem Stable.im (c : ∀ b, Commute a b) : W.Stable (W.im a) := by rintro b _ ⟨x, rfl⟩; exact ⟨_, act_comm (c b) x⟩

theorem Stable.comap (h : W.Stable K) (c : ∀ b, Commute a b) : W.Stable (K.comap (W.act a)) := fun b x m => by
  rw [mem_comap, act_comm (c b)]; exact h b _ m

abbrev Stable.sub (h : W.Stable K) : Mod Λ V where
  M := K
  finite := W.dim_ne K
  act := { toFun a := (W.act a).restrict (h a), map_one' := by ext; simp, map_mul' _ _ := by ext; simp
           map_zero' := by ext; simp, map_add' _ _ := by ext; simp }

abbrev Stable.quot (h : W.Stable K) : Mod Λ V where
  M := W.M ⧸ K
  finite := ne_top_of_le_ne_top W.finite (moduleLength_quotient_le K)
  act := { toFun a := K.mapQ K (W.act a) (h a), map_one' := by ext; simp, map_mul' _ _ := by ext; simp
           map_zero' := by ext; simp, map_add' _ _ := by ext; simp }

theorem Stable.short (h : W.Stable K) : h.sub.Short W h.quot :=
  ⟨K.subtype, K.mkQ, K.injective_subtype, LinearMap.exact_subtype_mkQ K, K.mkQ_surjective, fun _ _ => rfl, fun _ _ => rfl⟩

variable (W K K') in
structure Piece (X : Mod Λ V) : Prop where
  lo : W.Stable K
  hi : W.Stable K'
  le : K ≤ K'
  zero (a : Λ) : W.act a = 0 → X.act a = 0
  corank (a : Λ) : X.corank a = W.dim K' - W.dim (K ⊔ K'.map (W.act a))

theorem Piece.len_eq {X} (h : W.Piece K K' X) : X.len = W.dim K' - W.dim K := by simpa using h.corank 0

theorem Piece.self : W.Piece ⊥ ⊤ W := ⟨.bot, .top, bot_le, fun _ => id, by simp [Mod.corank]⟩

theorem Piece.of_maps (f : A.M →ₗ[V.R] W.M) (g : A.M →ₗ[V.R] Q.M) (i : Function.Injective f) (s : Function.Surjective g)
    (cf : ∀ a x, f (A.act a x) = W.act a (f x)) (cg : ∀ a x, g (A.act a x) = Q.act a (g x)) : W.Piece (g.ker.map f) f.range Q where
  lo := by rintro a _ ⟨x, m : g x = 0, rfl⟩; exact ⟨A.act a x, by simp [cg, m], cf ..⟩
  hi := by rintro a _ ⟨x, rfl⟩; exact ⟨_, cf ..⟩
  le := LinearMap.map_le_range
  zero a z := LinearMap.ext <| s.forall.2 fun x => by simp [← cg, show A.act a x = 0 from i (by simp [cf, z])]
  corank a := by
    have d (K : Submodule V.R A.M) : W.dim (K.map f) = A.dim K := by simp [dim_map, LinearMap.ker_eq_bot.2 i]
    rw [corank_of_onto g s cg, ← dim_top, ← d, ← d, Submodule.map_top, Submodule.map_sup]
    congr 3; ext; simp [cf]

theorem Piece.of_onto (h : W.Stable K') (le : K ≤ K') (g : h.sub.M →ₗ[V.R] Q.M) (s : Function.Surjective g)
    (cg : ∀ a x, g (h.sub.act a x) = Q.act a (g x)) (e : ∀ x, g x = 0 ↔ x.1 ∈ K) : W.Piece K K' Q := by
  have := Piece.of_maps (A := h.sub) K'.subtype g K'.injective_subtype s (fun _ _ => rfl) cg
  rwa [show g.ker = K.comap K'.subtype from Submodule.ext e, map_comap_subtype, range_subtype, inf_of_le_right le] at this

theorem Stable.within (h : W.Stable K) (k : W.Stable K') : k.sub.Stable (K.comap K'.subtype) := fun a _ => h a _

theorem Stable.piece (h : W.Stable K) (k : W.Stable K') (le : K ≤ K') : W.Piece K K' (h.within k).quot :=
  .of_onto k le (mkQ _) (mkQ_surjective _) (fun _ _ => rfl) fun _ => Quotient.mk_eq_zero _

theorem Stable.subquotient (h : W.Stable K) (k : W.Stable K') : (h.within k).quot.Subquotient W := ⟨_, _, _, k.short, (h.within k).short⟩

theorem Stable.short_within (h : W.Stable K) (h' : W.Stable K') (h'' : W.Stable K'') (l : K ≤ K') (l' : K' ≤ K'') :
    (h.within h').quot.Short (h.within h'').quot (h'.within h'').quot := by
  refine ⟨mapQ _ _ (inclusion l') fun _ => id, mapQ _ _ .id fun _ m => l m, (injective_iff_map_eq_zero _).2 ?_, ?_, ?_, fun a => ?_, fun a => ?_⟩ <;>
    refine (mkQ_surjective _).forall.2 fun x => ?_
  · exact fun e => (Quotient.mk_eq_zero _).2 (show x.1 ∈ K from (Quotient.mk_eq_zero (K.comap K''.subtype)).1 e)
  · refine (Quotient.mk_eq_zero _).trans ⟨fun m => ⟨mkQ _ ⟨x, m⟩, rfl⟩, ?_⟩
    rintro ⟨⟨z⟩, e⟩
    exact (K'.sub_mem_iff_right z.2).1 (l ((Submodule.Quotient.eq (K.comap K''.subtype)).1 e))
  exacts [⟨mkQ _ x, rfl⟩, rfl, rfl]

theorem Subquotient.piece (h : B.Subquotient W) : ∃ K K', W.Piece K K' B :=
  let ⟨_, _, _, ⟨f, _, i, _, _, cf, _⟩, _, g, _, _, s, _, cg⟩ := h; ⟨_, _, .of_maps f g i s cf cg⟩

theorem Subquotient.pieces (h : B.Subquotient W) (k : A.Short B Q) : ∃ K K' K'', W.Piece K K' A ∧ W.Piece K K'' B ∧ W.Piece K' K'' Q := by
  obtain ⟨_, X, _, ⟨f, -, i, -, -, cf, -⟩, -, g, -, -, s, -, cg⟩ := h
  obtain ⟨u, v, iu, e, sv, cu, cv⟩ := k
  have st : X.Stable (v ∘ₗ g).ker := fun a x (m : v (g x) = 0) => by simp [cg, cv, m]
  obtain ⟨p, hp⟩ : ∃ p : st.sub.M →ₗ[V.R] A.M, ∀ x, u (p x) = g x.1 :=
    ⟨(LinearEquiv.ofInjective u iu).symm ∘ₗ g.restrict (q := u.range) fun x m => (e _).1 m, fun x => by simp; rfl⟩
  refine ⟨_, _, _, ?_, .of_maps f g i s cf cg, .of_maps f (v ∘ₗ g) i (sv.comp s) cf (by simp [cg, cv])⟩
  have := Piece.of_maps (A := st.sub) (f ∘ₗ Submodule.subtype _) p (i.comp Subtype.val_injective)
    (fun x => let ⟨z, h⟩ := s (u x); ⟨⟨z, (e _).2 ⟨x, h.symm⟩⟩, iu (by rw [hp, h])⟩) (fun _ _ => cf ..) fun a x => iu (by rw [hp, cu, hp]; exact cg ..)
  rwa [LinearMap.range_comp, range_subtype, map_comp, show p.ker = g.ker.comap (Submodule.subtype _) by
    ext; simp [← hp, map_eq_zero_iff u iu], map_comap_subtype, inf_of_le_right (LinearMap.ker_le_ker_comp ..)] at this

end Mod

namespace IsGauge
variable {C : ℝ} {μ : ∀ ⦃V⦄, Mod Λ V → ℝ} (h : IsGauge Z C μ) {W A B Q : Mod Λ V} {K K' K'' : Submodule V.R W.M}
include h

theorem smul {W' : Mod Λ V'} (l : W.Lies Z) (l' : W'.Lies Z) {s : ℝ} (pos : 0 < s) (e : ∀ a, W.corank a = s * W'.corank a) : μ W = s * μ W' := by
  rw [h.linear l l' l' (half_pos pos) (half_pos pos) fun a => by rw [e]; ring]; ring

theorem congr {W' : Mod Λ V'} (l : W.Lies Z) (l' : W'.Lies Z) (e : ∀ a, W.corank a = W'.corank a) : μ W = μ W' := by
  simpa using h.smul l l' one_pos (by simpa)

theorem piece_le (l : W.Lies Z) (a : W.Piece K K' A) (b : W.Piece K K'' B) (q : W.Piece K' K'' Q) : μ B ≤ μ A + μ Q := by
  have e {K K' X} (p : W.Piece K K' X) : μ X = μ (p.lo.within p.hi).quot :=
    have q := p.lo.piece p.hi p.le
    h.congr (l.of_zero p.zero) (l.of_zero q.zero) fun a => by rw [p.corank, q.corank]
  rw [e a, e b, e q]
  exact h.subadditive (l.of_zero (b.lo.piece b.hi b.le).zero) (a.lo.short_within a.hi q.hi a.le q.le)

end IsGauge
end FormsAsCovers.Bound.Flat
