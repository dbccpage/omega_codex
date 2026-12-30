import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.TopClass.PrimitivesWithSupports
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Stalks
noncomputable section
open Filter Topology Set
namespace ArtinSoluble.L.BerkovichSpaces
open C.Rec
variable {p : ℕ} [Fact p.Prime] {R S : Type} [CommRing R] [Algebra ℂ_[p] R] [CommRing S] [Algebra ℂ_[p] S]
  {f : R →ₐ[ℂ_[p]] S} {Z : Set (Pt p R)} {Z' : Set (Pt p S)} {k l : ℤ}
namespace Top
variable {T : Type} [CommRing T] [Algebra ℂ_[p] T] {g : R →ₐ[ℂ_[p]] T} {E : T →ₐ[ℂ_[p]] S} {e : ℕ → T →ₐ[ℂ_[p]] S} {φ ψ : AlexanderSpanierDeRhamCochain p T} {W : Set (Pt p T)}

theorem proper_image (h : IsProper f Z' Z) (e : E.comp g = f) : IsProper g (Pt.comap E '' Z') Z := by
  subst e
  exact ⟨mapsTo_image_iff.2 h.1, fun V a b => by rw [above, ← image_inter_preimage]; exact (h.2 V a b).image (Pt.continuous_comap E)⟩

theorem proper_onto (h : IsProper f Z' Z) (e : E.comp g = f) : IsProper E Z' (Pt.comap E '' Z') := by
  refine ⟨mapsTo_image _ _, fun V a b => ?_⟩
  convert (h.2 _ ((proper_image h e).1.mono_left a).image_subset (b.image (Pt.continuous_comap g))).inter_right (b.isClosed.preimage (Pt.continuous_comap E)) using 1
  subst e; exact Set.ext fun y => ⟨fun m => ⟨⟨m.1, _, m.2, rfl⟩, m.2⟩, fun m => ⟨m.1.1, m.2⟩⟩

theorem isIso_image (h : IsProper f Z' Z) (e : E.comp g = f) (d : ∀ y ∈ Z', ∀ z ∈ Z', ∀ a, ∀ ε > 0, ∃ b, y (a - E b) < ε ∧ z (a - E b) < ε) :
    IsIso E Z' (Pt.comap E '' Z') := by
  refine ⟨proper_onto h e, InjOn.bijOn_image fun y u z v q => Pt.ext fun a => eq_of_forall_dist_le fun ε pos => ?_,
    fun y m a ε pos => (d y m y m a ε pos).imp fun b h => ⟨1, by simpa using h⟩⟩
  obtain ⟨b, u, v⟩ := d y u z v a _ (half_pos pos)
  have q : y (E b) = z (E b) := DFunLike.congr_fun q b
  have u := abs_lt.1 ((abs_sub_map_le_sub y _ _).trans_lt u); have v := abs_lt.1 ((abs_sub_map_le_sub z _ _).trans_lt v)
  exact abs_le.2 ⟨by linarith, by linarith⟩

variable (g Z) in
def Bd (φ : AlexanderSpanierDeRhamCochain p T) : Prop := ∃ V ⊆ Z, IsCompact V ∧ ∀ y : Pt p T, y.comap g ∈ Z \ V → φ ∈ deRhamComplex.null y

theorem Bd.imp (h : Bd Z g φ) (H : ∀ y, φ ∈ deRhamComplex.null y → ψ ∈ deRhamComplex.null y) : Bd Z g ψ := let ⟨V, a, b, c⟩ := h; ⟨V, a, b, fun y m => H y (c y m)⟩
theorem Bd.add : Bd Z g φ → Bd Z g ψ → Bd Z g (φ + ψ) := fun ⟨_, a, b, c⟩ ⟨_, a', b', c'⟩ =>
  ⟨_, union_subset a a', b.union b', fun y m => add_mem (c y ⟨m.1, mt .inl m.2⟩) (c' y ⟨m.1, mt .inr m.2⟩)⟩
theorem Bd.sub (h : Bd Z g φ) (h' : Bd Z g ψ) : Bd Z g (φ - ψ) := sub_eq_add_neg φ ψ ▸ h.add (h'.imp fun _ => neg_mem)
theorem Bd.map (h : Bd Z g φ) (e : E.comp g = f) : Bd Z f (AlexanderSpanierDeRhamCochain.map E φ) := let ⟨V, a, b, c⟩ := h; e ▸ ⟨V, a, b, fun _ m => AlexanderSpanierDeRhamCochain.null_map (c _ m)⟩
theorem bd_map {φ} (h : deRhamComplex.Chain Z k φ) : Bd Z g (AlexanderSpanierDeRhamCochain.map g φ) := let ⟨V, a, b, c⟩ := h.3; ⟨V, a, b, fun _ m => AlexanderSpanierDeRhamCochain.null_map (c _ m)⟩

theorem Bd.chain (h : Bd Z g φ) (pr : IsProper g W Z) (d : φ ∈ deRhamComplex.deg k) (r : ∀ y ∈ W, φ ∈ deRhamComplex.reg y) : deRhamComplex.Chain W k φ :=
  let ⟨V, a, b, c⟩ := h; ⟨d, r, _, inter_subset_left, pr.2 V a b, fun y m => c y ⟨pr.1 m.1, not_and.1 m.2 m.1⟩⟩

theorem exists_bd (hZ : IsSpace Z) (pr : IsProper g W Z) (c : deRhamComplex.Chain W k φ) : ∃ ψ, deRhamComplex.Chain W k ψ ∧ Bd Z g ψ ∧ deRhamComplex.NullOn W (φ - ψ) := by
  obtain ⟨K, le, cp, n⟩ := c.3
  have cp := cp.image (Pt.continuous_comap g)
  obtain ⟨u, hu, e⟩ := isSoft_deRham.exists_lift hZ ⟨_, cp.isClosed, right_eq_inter.2 (pr.1.mono_left le).image_subset⟩
    (closed_of (A := univ) one_cocycle (by simpa using cp) (by simp)).1
  have b := (bd_map (g := g) hu).imp fun _ => AlexanderSpanierDeRhamCochain.mul_null φ
  refine ⟨_, b.chain pr (by simpa using AlexanderSpanierDeRhamCochain.deg_mul c.1 (AlexanderSpanierDeRhamCochain.deg_map hu.1)) fun y m => AlexanderSpanierDeRhamCochain.reg_mul (c.2 y m) (AlexanderSpanierDeRhamCochain.reg_map (hu.2 _ (pr.1 m))), b, fun y m => ?_⟩
  rw [← mul_one_sub, ← map_one (AlexanderSpanierDeRhamCochain.map g), ← map_sub]
  by_cases q : y ∈ K
  exacts [AlexanderSpanierDeRhamCochain.mul_null _ (AlexanderSpanierDeRhamCochain.null_map (e _ ⟨y, q, rfl⟩)), AlexanderSpanierDeRhamCochain.null_mul (n y ⟨m, q⟩) _]

variable (f Z Z' g E e) in
structure IsLim : Prop where
  space : IsSpace Z
  proper : IsProper f Z' Z
  lim : E.comp g = f
  comp : ∀ n, (e n).comp g = f
  eq : ∀ a, ∀ᶠ n in atTop, e n a = E a

namespace IsLim
variable (h : IsLim f Z Z' g E e)
include h

theorem spread (b : Bd Z g φ) {P : Pt p T → Prop} (op : IsOpen {y | P y}) (nu : ∀ y, φ ∈ deRhamComplex.null y → P y) (H : ∀ y ∈ Pt.comap E '' Z', P y) :
    ∀ᶠ n in atTop, ∀ y ∈ Pt.comap (e n) '' Z', P y := by
  obtain ⟨V, a, b, c⟩ := b
  have (y : Pt p S) : Tendsto (fun q : ℕ × Pt p S => q.2.comap (e q.1)) (atTop ×ˢ 𝓝 y) (𝓝 (y.comap E)) :=
    Pt.isEmbedding.tendsto_nhds_iff.2 (tendsto_pi_nhds.2 fun a => (((Pt.continuous_val (E a)).tendsto y).comp tendsto_snd).congr'
      (((h.eq a).prod_inl _).mono fun q e => congrArg q.2 e.symm))
  have : ∀ᶠ q : ℕ × Pt p S in atTop ×ˢ 𝓝ˢ (above f Z' V), P (q.2.comap (e q.1)) :=
    (h.proper.2 V a b).mem_prod_nhdsSet_of_forall fun y m => this y (op.mem_nhds (H _ ⟨y, m.1, rfl⟩))
  refine this.curry.mono fun n q => forall_mem_image.2 fun y m => ?_
  by_cases v : y.comap f ∈ V
  exacts [q.self_of_nhdsSet y ⟨m, v⟩, nu _ (c _ (by rw [Pt.comap_comap, h.comp]; exact ⟨h.proper.1 m, v⟩))]

theorem chain (b : Bd Z g φ) (c : deRhamComplex.Chain (Pt.comap E '' Z') k φ) : ∀ᶠ n in atTop, deRhamComplex.Chain (Pt.comap (e n) '' Z') k φ :=
  (h.spread b (isSoft_deRham.isOpen_reg _ _ c.1) (fun _ => AlexanderSpanierDeRhamCochain.reg_of_null) c.2).mono fun n => b.chain (proper_image h.proper (h.comp n)) c.1

theorem exact (b : Bd Z g φ) (c : deRhamComplex.Exact (Pt.comap E '' Z') k φ) : ∀ᶠ n in atTop, deRhamComplex.Exact (Pt.comap (e n) '' Z') k φ := by
  obtain ⟨u, hu, e⟩ := c.2; obtain ⟨v, hv, b', q⟩ := exists_bd h.space (proper_image h.proper h.lim) hu
  filter_upwards [h.chain b' hv, h.spread (b.sub (b'.imp fun _ => AlexanderSpanierDeRhamCochain.null_D)) (isSoft_deRham.isOpen_null k (φ - AlexanderSpanierDeRhamCochain.D v) (sub_mem c.1 (by simpa using AlexanderSpanierDeRhamCochain.deg_D hv.1)))
    (fun _ => id) fun y m => by simpa [d_eq] using add_mem (e y m) (AlexanderSpanierDeRhamCochain.null_D (q y m))] with n a b using ⟨c.1, v, a, b⟩

theorem homotopy (b : Bd Z g φ) (c : deRhamComplex.Closed (Pt.comap E '' Z') k φ) : ∀ᶠ n in atTop, deRhamComplex.Exact Z' k (AlexanderSpanierDeRhamCochain.map E φ - AlexanderSpanierDeRhamCochain.map (e n) φ) := by
  obtain ⟨A, _, _, u, v, F, d, Fu, Fv, du, dv, eq⟩ : ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℂ_[p] A) (u : T →ₐ[ℂ_[p]] A) (v : S →ₐ[ℂ_[p]] A)
      (F : A →ₐ[ℂ_[p]] S) (d : ℕ → A →ₐ[ℂ_[p]] S), F.comp u = E ∧ (∀ a, F (v a) = a) ∧ (∀ n, (d n).comp u = e n) ∧ (∀ n, (d n).comp (v.comp E) = E) ∧
      (v.comp E).comp g = u.comp g ∧ IsLim f Z Z' (u.comp g) F d := by
    let A : Subalgebra ℂ_[p] (Option ℕ → S) :=
      { carrier := {a | ∀ᶠ n in atTop, a (some n) = a none}
        algebraMap_mem' _ := .of_forall fun _ => rfl
        add_mem' a b := (Eventually.and a b).mono (by simp +contextual)
        mul_mem' a b := (Eventually.and a b).mono (by simp +contextual) }
    exact ⟨A, inferInstance, inferInstance, (Pi.algHom _ _ fun o : Option ℕ => o.elim E e).codRestrict A h.eq, (Pi.constAlgHom _ _ _).codRestrict A fun _ => .of_forall fun _ => rfl,
      (Pi.evalAlgHom _ _ none).comp A.val, fun n => (Pi.evalAlgHom _ _ (some n)).comp A.val, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
      AlgHom.ext fun a => Subtype.ext (funext (Option.rec rfl fun n => AlgHom.congr_fun (h.lim.trans (h.comp n).symm) a)), h.1, h.2, h.3, h.4, fun a => a.2⟩
  have pr := proper_image h.proper eq.2.lim
  have cl (w : T →ₐ[ℂ_[p]] A) (e : F.comp w = E) (q : w.comp g = u.comp g) : deRhamComplex.Closed (Pt.comap F '' Z') k (AlexanderSpanierDeRhamCochain.map w φ) :=
    have c := (cocycle c).map (f := w) (Z' := Pt.comap F '' Z') (mapsTo_image_iff.2 fun y m => ⟨y, m, e ▸ rfl⟩)
    ⟨(b.map q).chain pr c.1 c.2, c.3⟩
  have FE : F.comp (v.comp E) = E := AlgHom.ext fun _ => Fv _
  filter_upwards [eq.2.exact ((b.map eq.1).sub (b.map rfl)) ((((isIso_image h.proper eq.2.lim fun _ _ _ _ a _ pos => ⟨v a, by simpa [Fv]⟩).deRham_bijective_of_isIso
    (proper_space pr h.space) k).exact _ ((cl _ FE eq.1).sub (cl u Fu rfl))).1 (by simpa only [map_sub, AlexanderSpanierDeRhamCochain.map_map, FE, Fu, sub_self] using Cx.Exact.zero))] with n q
  simpa only [map_sub, AlexanderSpanierDeRhamCochain.map_map, du, dv] using q.map (proper_onto h.proper (eq.2.comp n))

theorem closed (c : deRhamComplex.Closed (Pt.comap E '' Z') k φ) :
    ∀ᶠ n in atTop, ∃ ψ, deRhamComplex.Closed (Pt.comap (e n) '' Z') k ψ ∧ deRhamComplex.Exact Z' k (AlexanderSpanierDeRhamCochain.map E φ - AlexanderSpanierDeRhamCochain.map (e n) ψ) := by
  obtain ⟨ψ, ch, b, q⟩ := exists_bd h.space (proper_image h.proper h.lim) c.1
  have z : deRhamComplex.NullOn (Pt.comap E '' Z') (AlexanderSpanierDeRhamCochain.D ψ) := fun y m => by simpa [d_eq] using sub_mem (c.2 y m) (AlexanderSpanierDeRhamCochain.null_D (q y m))
  filter_upwards [h.chain b ch, h.spread b (isSoft_deRham.isOpen_null _ _ (AlexanderSpanierDeRhamCochain.deg_D ch.1)) (fun _ => AlexanderSpanierDeRhamCochain.null_D) z, h.homotopy b ⟨ch, z⟩] with n u v w
  exact ⟨ψ, ⟨u, v⟩, by simpa using ((exact_null (sub_mem c.deg ch.1) q).map (proper_onto h.proper h.lim)).add w⟩
end IsLim
end Top
end ArtinSoluble.L.BerkovichSpaces
