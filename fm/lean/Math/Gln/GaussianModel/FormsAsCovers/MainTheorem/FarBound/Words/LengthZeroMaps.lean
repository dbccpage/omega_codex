import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Words.Lattices

noncomputable section

namespace FormsAsCovers.Summit.Far.Words

open FormsAsCovers.Bound.Flat Function

variable {G A B I : Type} {V U : Values} {P Q W : Mod ℤ V} {f : P.M →ₗ[V.R] Q.M} {g : Q.M →ₗ[V.R] W.M}

structure Null (f : P.M →ₗ[V.R] Q.M) : Prop where
  onto : codim f ≤ 0
  len : P.len ≤ Q.len

theorem real_eq_dim (P : Mod ℤ V) (X Y : Submodule V.R P.M) : (length V).real X Y = P.dim (X ⊔ Y) - P.dim Y := by
  have := (length V).real_add_of_le (le_sup_right (a := X) (b := Y)) bot_le ((length_bot _).trans_ne (P.dim_ne _))
  rw [QuaternionForms.Gauge.real_sup_self] at this
  simpa only [QuaternionForms.Gauge.real, length_bot, Mod.dim] using eq_sub_of_add_eq this

theorem length_eq_zero {X Y : Submodule V.R P.M} : length V X Y = 0 ↔ P.dim (X ⊔ Y) ≤ P.dim Y := by
  rw [← (length V).real_eq_zero_iff (ne_top_of_le_ne_top ((length_bot X).trans_ne (P.dim_ne _)) ((length V).anti_right bot_le)), ← sub_nonpos, ← real_eq_dim]
  exact ((length V).real_nonneg X Y).ge_iff_eq'.symm

namespace Null

variable (h : Null f)
include h

theorem ker : P.dim f.ker ≤ 0 := by linarith [h.onto, h.len, codim_eq f]
theorem len_eq : P.len = Q.len := by linarith [h.onto, h.len, codim_eq f, P.dim_nonneg f.ker]
theorem dim_map (X : Submodule V.R P.M) : Q.dim (X.map f) = P.dim X := by linarith [h.ker, dim_map_le f X, le_dim_map f X]

theorem dim_comap (X : Submodule V.R Q.M) : P.dim (X.comap f) = Q.dim X := by
  linarith [h.onto, le_dim_comap f X, h.dim_map (X.comap f), Q.dim_mono (X.map_comap_le f)]

theorem comp (k : Null g) : Null (g ∘ₗ f) := ⟨by linarith [(codim_comp f g).2, h.onto, k.onto], h.len.trans k.len⟩

theorem of_square {P' Q' : Mod ℤ V} {f' : P'.M →ₗ[V.R] Q'.M} (p : P.M →ₗ[V.R] P'.M) {q : Q.M →ₗ[V.R] Q'.M} (o : Surjective q) (e : f' ∘ₗ p = q ∘ₗ f) (l : P'.len ≤ Q'.len) :
    Null f' := ⟨by linarith [(codim_comp p f').1, e ▸ (codim_comp f q).2, codim_onto q o, h.onto], l⟩

end Null

theorem Null.embed {M : I → Mod ℤ V} (F : Embed U M) {i j f} (h : Null (P := M i) (Q := M j) f) : Null (F.map i j f) := by
  have e (i) : (F.obj i).len = 1 * (M i).len := (F.like i Empty.elim).len
  exact ⟨by simpa [codim, F.rank, e] using h.onto, by simpa [e] using h.len⟩

namespace Ops.IsHom

variable {X Y : Ops G V} {f : X.M →ₗ[V.R] Y.M} (hom : X.IsHom Y .univ f) (h : Null f) {Z Z' : Submodule V.R X.M} {T T' : Submodule V.R Y.M}
include hom h

theorem type_eq : X.type = Y.type := funext fun p => by
  let M (X : Ops G V) (ι : Type) [Fintype ι] := (pi fun _ : ι => X).space
  have null (ι : Type) [Fintype ι] : Null (P := M X ι) (Q := M Y ι) (f.compLeft ι) := by
    refine ⟨?_, (len_pi _).trans_le ((Finset.sum_le_sum fun _ _ => h.len).trans (len_pi fun _ : ι => Y).ge)⟩
    rw [codim, LinearMap.range_compLeft, dim_pi, len_pi, ← Finset.sum_sub_distrib]
    exact Finset.sum_nonpos fun _ _ => h.onto
  have ker {κ : Type} [Fintype κ] (b : κ → p.ι → _) : (M X p.ι).dim (⨅ k, (X.row (b k)).ker) = (M Y p.ι).dim (⨅ k, (Y.row (b k)).ker) := by
    let m (X : Ops G V) : (M X p.ι).M →ₗ[V.R] (M X κ).M := .pi fun k => X.row (b k)
    have e : m Y ∘ₗ f.compLeft p.ι = f.compLeft κ ∘ₗ m X := LinearMap.ext fun x => funext fun k => show Y.row (b k) (f ∘ x) = f (X.row (b k) x) by simp [row, hom.act]
    have a := codim_comp (P := M X p.ι) (f.compLeft p.ι) (m Y)
    rw [e, codim.eq_1 (_ ∘ₗ _), LinearMap.range_comp, (null κ).dim_map, ← (null κ).len_eq, ← codim, codim_eq (m X), codim_eq (m Y)] at a
    rw [← LinearMap.ker_pi, ← LinearMap.ker_pi]
    exact show (M X p.ι).dim (m X).ker = (M Y p.ι).dim (m Y).ker by linarith [a.1, a.2, (null κ).len_eq, (null p.ι).len_eq, (null p.ι).onto]
  have eq (X : Ops G V) : X.type p = (M X p.ι).dim (⨅ k, (X.row (p.b k)).ker) - (M X p.ι).dim (⨅ k : Option _, (X.row (k.elim p.a p.b)).ker) := by
    rw [iInf_option, inf_comm]; exact Mod.dim_map (A := M X p.ι) ..
  rw [eq, eq, ker, ker]

variable (a : X.Stable Z) (b : Y.Stable T) (le : Z ≤ T.comap f) (dim : Y.space.dim T = X.space.dim Z)
include le dim

theorem type_quot : a.quot.type = b.quot.type :=
  (hom.quot a b le).type_eq (h.of_square (P' := a.quot.space) (Q' := b.quot.space) Z.mkQ T.mkQ_surjective rfl (by rw [a.len_quot, b.len_quot, h.len_eq, dim]))

theorem type_piece (a' : X.Stable Z') (b' : Y.Stable T') (le' : Z' ≤ T'.comap f) (dim' : Y.space.dim T' = X.space.dim Z') (z : Z' ≤ Z) (t : T' ≤ T) :
    (a.piece a').type = (b.piece b').type := by
  let g : (a.piece a').M →ₗ[V.R] (b.piece b').M := (Z'.mapQ T' f le').restrict (by rintro _ ⟨x, m, rfl⟩; exact ⟨_, le m, rfl⟩)
  let p : a.sub.M →ₗ[V.R] b.sub.M := f.restrict le
  have := dim_map_le (P := b.sub.space) (Q := Y.space) T.subtype p.range
  rw [← LinearMap.range_comp, show T.subtype ∘ₗ p = f ∘ₗ Z.subtype from rfl, LinearMap.range_comp, Z.range_subtype, h.dim_map, ← dim] at this
  exact type_eq (f := g) (fun c m x => Subtype.ext (hom.quot a' b' le' c m x)) <| Null.of_square (f := p) ⟨sub_nonpos.2 this, dim.ge⟩ (f' := g) (Z'.mkQ.submoduleMap Z)
    (T'.mkQ.submoduleMap_surjective T) rfl (by rw [a.len_piece, b.len_piece, sup_eq_left.2 z, sup_eq_left.2 t, dim, dim'])

end Ops.IsHom

theorem Ops.Stable.closure {X : Ops G V} {Z} (h : X.Stable Z) : X.Stable ((length V).closure Z) := fun g =>
  closure_le_comap ((length V).eq_zero (Submodule.map_le_iff_le_comap.2 (h g)))

end FormsAsCovers.Summit.Far.Words
