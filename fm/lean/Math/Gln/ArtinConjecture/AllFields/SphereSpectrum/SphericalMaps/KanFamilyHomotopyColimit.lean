import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphericalMaps.OpenStars
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphericalMaps.KanExtension
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphericalMaps.HomotopyColimits.CechComplex
import Gln.ArtinConjecture.AllFields.Chains.Orbits
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Function
open scoped TensorProduct
namespace ArtinAllFields.SphereSpectrum
open Ch
variable {p : ℕ} {I J K : Type} [SmallCategory I] [SmallCategory J] [SmallCategory K]
  [Fact p.Prime] {V W M : Type} [AddCommGroup M] {A : J → Type} [∀ j, AddCommGroup (A j)] [∀ j, Mean p (A j)] [∀ j, Module (ZMod p) (A j)]

theorem Act.isCofib (T : Act J V) : IsCocartesianFibration T.pr := fun i j φ =>
  ⟨⟨j, i.l.map (T.act φ), by simp [i.ne]⟩, ⟨φ, List.Subset.refl _⟩, .refl _, Category.comp_id _, fun k θ ψ (e : φ ≫ ψ = θ.1) =>
    ⟨⟨ψ, by rw [← T.list_comp, e]; exact θ.2⟩, ⟨Subtype.ext e, rfl⟩, fun _ h => Subtype.ext h.2⟩⟩

def Act.fib (T : Act J V) (j : J) : HomotopyColimitChains.Fib (HomotopyColimitChains.NonemptyVertexList V) T.pr j :=
  ⟨{ obj l := ⟨j, l.l, l.ne⟩, map θ := ⟨𝟙 j, by rw [T.list_id]; exact θ.le⟩, map_comp _ _ := Subtype.ext (Category.comp_id _).symm },
    fun _ => .refl _, fun _ => Category.comp_id _, fun i φ => ⟨⟨i.l.map (T.act φ), by simp [i.ne]⟩, ⟨φ, List.Subset.refl _⟩, Category.comp_id _,
      fun k θ e => by
        obtain rfl : θ.1 = φ := (Category.comp_id _).symm.trans e
        exact ⟨homOfLE θ.2, Subtype.ext (Category.comp_id _), fun _ _ => rfl⟩⟩⟩

theorem HomotopyColimitChains.add_desc {R Γ B : Type} [CommRing R] [Group Γ] [AddCommGroup B] [Module R B] {Φ : Sys R Γ V B} (v : Φ.Valid) (η : List V → B → M)
    (nil : ∀ a, η [] a = 0) (add : ∀ s, ∀ a ∈ Φ.sub s, ∀ b ∈ Φ.sub s, η s (a + b) = η s a + η s b) (null : ∀ s, ∀ a ∈ Φ.null s, η s a = 0)
    (inv : ∀ γ s, ∀ a ∈ Φ.sub s, η (s.map (Φ.act γ)) (Φ.ρ γ a) = η s a) : ∃ μ : Φ.Ch →+ M, ∀ s, ∀ a ∈ Φ.sub s, μ (Φ.of s a) = η s a := by
  let _ : Module R (R →+ M) :=
    { smul r f := f.comp (.mulRight r), one_smul f := AddMonoidHom.ext fun x => congrArg f (mul_one x)
      mul_smul a b f := AddMonoidHom.ext fun x => congrArg f (mul_assoc x a b).symm, smul_zero _ := rfl, smul_add _ _ _ := rfl
      add_smul a b f := AddMonoidHom.ext fun x => (congrArg f (mul_add x a b)).trans (map_add f _ _)
      zero_smul f := AddMonoidHom.ext fun x => (congrArg f (mul_zero x)).trans (map_zero f) }
  classical
  obtain ⟨θ, z, h⟩ : ∃ θ : List V → B → R →+ M, (∀ a, θ [] a = 0) ∧ ∀ {s a}, a ∈ Φ.sub s → ∀ r, θ s a r = η s (r • a) :=
    ⟨fun s a => if h : a ∈ Φ.sub s then .mk' (fun r => η s (r • a)) fun x y => by
      rw [add_smul, add _ _ (Submodule.smul_mem _ _ h) _ (Submodule.smul_mem _ _ h)] else 0,
      fun a => dite_eq_right_iff.2 fun _ => AddMonoidHom.ext fun _ => nil _, fun h r => by simp [h]⟩
  have : Φ.IsCo θ := by
    refine ⟨z, fun s => ⟨fun a m b n => ?_, fun c a m => ?_⟩, fun s a m n => ?_, fun γ s a m n => ?_⟩ <;> ext r
    · rw [AddMonoidHom.add_apply, h m, h n, h (add_mem m n), smul_add, add _ _ (Submodule.smul_mem _ _ m) _ (Submodule.smul_mem _ _ n)]
    · rw [h (Submodule.smul_mem _ _ m), smul_smul, ← h m]; rfl
    · exact (h m r).trans (null _ _ (Submodule.smul_mem _ _ n))
    · rw [h m, h n, ← (v.lin γ).2, inv _ _ _ (Submodule.smul_mem _ _ m)]
  exact ⟨.mk' (Φ.desc θ · 1) (by simp), fun s a m => by rw [AddMonoidHom.mk'_apply, this.desc_of m, h m, one_smul]⟩

namespace Fam
variable (F : Fam p V A)

theorem isKan_inc : IsKan F.pr F.star.cx F.cx fun x => F.inc x := by
  refine .of_fibres F.inc_isMap fun j => ⟨_, _, F.fib j, ?_⟩
  let el (s : List V) (a : A j) (l : HomotopyColimitChains.NonemptyVertexList V) : (F.star.cx.comap (F.fib j).w).M l := F.star.of ((F.fib j).w.obj l) s a
  have val {s a} (l : HomotopyColimitChains.NonemptyVertexList V) (m : a ∈ F.sub j (l.l ++ s)) : (F.fib j).leg F.inc_isMap l (el s a l) = F.of j s a := by
    rw [HomotopyColimitChains.Fib.leg_apply, F.inc_of (x := (F.fib j).w.obj l) (s := s) m]; exact F.cx.map_id j (F.of j s a)
  have cone (l v s) : F.sub j (l ++ v :: s) ≤ F.sub j (v :: l ++ v :: s) := F.sub_anti j (by simp) (by simp)
  obtain ⟨η, nil, hη⟩ : ∃ η : List V → List V → A j → HomotopyColimitChains.CechDirectSum (F.star.cx.comap (F.fib j).w), (∀ l a, η l [] a = 0) ∧
      ∀ l v s a, η l (v :: s) a = HomotopyColimitChains.CechDirectSum.of ⟨v :: l, List.cons_ne_nil _ _⟩ (el (v :: s) a ⟨v :: l, List.cons_ne_nil _ _⟩) :=
    ⟨fun l s a => s.casesOn 0 fun v s => HomotopyColimitChains.CechDirectSum.of ⟨v :: l, List.cons_ne_nil _ _⟩ (el (v :: s) a ⟨v :: l, List.cons_ne_nil _ _⟩),
      fun _ _ => rfl, fun _ _ _ _ => rfl⟩
  have add' {s a b} (l : HomotopyColimitChains.NonemptyVertexList V) (m : a ∈ F.sub j (l.l ++ s)) (n : b ∈ F.sub j (l.l ++ s)) : el s (a + b) l = el s a l + el s b l :=
    of_add (F := F.star) (j := (F.fib j).w.obj l) (s := s) m n
  have null' {s a} (l : HomotopyColimitChains.NonemptyVertexList V) (m : a ∈ F.null j (l.l ++ s)) : el s a l = 0 := of_null (F := F.star) (j := (F.fib j).w.obj l) (s := s) m
  have add l s (ne : s ≠ []) a (m : a ∈ F.sub j (l ++ s)) b (n : b ∈ F.sub j (l ++ s)) : η l s (a + b) = η l s a + η l s b := by
    obtain ⟨v, s, rfl⟩ := List.exists_cons_of_ne_nil ne
    rw [hη, hη, hη, add' ⟨v :: l, List.cons_ne_nil _ _⟩ (cone l v s m) (cone l v s n), map_add]
  have null l s (ne : s ≠ []) a (_ : a ∈ F.sub j (l ++ s)) (m : a ∈ F.null j (l ++ s)) : η l s a = 0 := by
    obtain ⟨v, s, rfl⟩ := List.exists_cons_of_ne_nil ne
    rw [hη, null' _ (F.null_anti j (by simp) (by simp) m), map_zero]
  have cv := (F.fib j).isCover F.inc_isMap fun {T} z a k => ind z (fun s ne a m => by
    obtain ⟨v, s, rfl⟩ := List.exists_cons_of_ne_nil ne
    rw [← val ⟨[v], List.cons_ne_nil _ _⟩ (cone [] v s m)]; exact k _ _) a
  refine (HomotopyColimitChains.CechDirectSum.exact cv (G := V × List V × A j) (·.1) (fun g l => g.2.2 ∈ F.sub j (l ++ g.1 :: g.2.1)) (fun g => el (g.1 :: g.2.1) g.2.2)
    (fun g l t θ m => ⟨F.sub_anti j (by simp) (by simp [show t.l ⊆ l.l from θ.le]) m, ?_⟩) (fun _ _ m => cone _ _ _ m)
    (fun l T z a k => ind (F := F.star) (j := (F.fib j).w.obj l) (P := T) z (fun s ne a m => ?_) a) (fun l => ?_) ?_).ho cv
  · exact (push_of (F := F.star) (s := g.1 :: g.2.1) ((F.fib j).w.map θ) m).trans
      (congrArg₂ (F.star.of ((F.fib j).w.obj t)) (F.list_id j _) (F.map_id j g.2.2))
  · obtain ⟨v, s, rfl⟩ := List.exists_cons_of_ne_nil ne
    exact k (v, s, a) m
  · have : F.star.IsCo ((F.fib j).w.obj l) (η l.l) := ⟨nil _, add l.l, null l.l⟩
    exact ⟨(F.star.sys ((F.fib j).w.obj l)).desc (η l.l), fun g m => (this.desc_of (s := g.1 :: g.2.1) m).trans (hη _ _ _ _)⟩
  · have : F.IsCo j (η []) := ⟨nil _, add [], null []⟩
    exact ⟨(F.sys j).desc (η []), fun g l m => by rw [val l m, this.desc_of (F.sub_anti j (by simp) (by simp) m), hη]⟩

structure Covers {R Γ : Type} [CommRing R] [Group Γ] (j : J) [Module R (A j)] (ι : Γ →* CategoryTheory.End j) (Φ : Sys R Γ V (A j)) : Prop where
  valid : Φ.Valid
  act : ∀ γ x, F.act (ι γ) x = Φ.act γ x
  map : ∀ γ a, F.map (ι γ) a = Φ.ρ γ a
  sub : ∀ s a, a ∈ F.sub j s ↔ a ∈ Φ.sub s
  null : ∀ s a, a ∈ F.null j s ↔ a ∈ Φ.null s

theorem isKan_orbits {R : Type} [CommRing R] [∀ j, Module R (A j)] {Γ : J → Type} [∀ j, Group (Γ j)] {ι : ∀ j, Γ j →* CategoryTheory.End j} {u : J ⥤ K}
    (q : IsQuot u ι) {Φ : ∀ j, Sys R (Γ j) V (A j)} (c : ∀ j, F.Covers j (ι j) (Φ j)) {Y : Cx p K} (E : ∀ j, (Φ j).Ch ≃+ Y.M (u.obj j)) {f}
    (m : IsMap u F.cx Y 0 f) (h : ∀ j s, s ≠ [] → ∀ a ∈ F.sub j s, f j (F.of j s a) = E j ((Φ j).of s a)) : IsKan u F.cx Y f := by
  classical
  refine .of_fibres m (q.obj.forall.2 fun j => ⟨_, _, q.fib j, ?_⟩)
  specialize c j
  have val k x : (q.fib j).leg m k x = f j x := Y.map_id _ _
  have mv γ {s a} (k : a ∈ F.sub j s) : F.push (ι j γ) (F.of j s a) = F.of j (s.map ((Φ j).act γ)) ((Φ j).ρ γ a) := by
    rw [push_of _ k, funext (c.act γ), c.map]
  have mem γ {s a} (k : a ∈ F.sub j s) := (c.sub _ _).2 (c.valid.sub_act γ s a ((c.sub _ _).1 k))
  have inv γ x : f j (F.push (ι j γ) x) = f j x := (m.nat _ x).trans (by rw [q.triv, Y.map_id])
  have su : Surjective (f j) := (E j).surjective.forall.2 (Sys.Ch.ind' ⟨0, by rw [m.map_zero, map_zero]⟩
    (fun s n a k => ⟨_, h j s n a ((c.sub _ _).2 k)⟩) fun _ _ ⟨x, a⟩ ⟨y, b⟩ => ⟨x + y, by rw [m.add, a, b, map_add]⟩)
  have desc {N : Type} [AddCommGroup N] [Module (ZMod p) N] (l : F.FamilyChains j →ₗ[ZMod p] N) (k : ∀ γ x, l (F.push (ι j γ) x) = l x) :
      ∃ μ : Y.M (u.obj j) →ₗ[ZMod p] N, ∀ x, μ (f j x) = l x := by
    obtain ⟨μ, e⟩ := HomotopyColimitChains.add_desc c.valid (fun s a => l (F.of j s a)) (by simp)
      (fun s a x b y => by rw [of_add ((c.sub _ _).2 x) ((c.sub _ _).2 y), map_add]) (fun s a x => by rw [of_null ((c.null _ _).2 x), map_zero])
      fun γ s a x => by rw [← mv γ ((c.sub _ _).2 x), k]
    exact ⟨(μ.comp (E j).symm.toAddMonoidHom).toZModLinearMap p, ext _ _ (fun _ _ => by rw [m.add, map_add]) (map_add l) fun s n a x => by
      rw [h j s n a x]; simpa using e s a ((c.sub _ _).1 x)⟩
  obtain ⟨fr, hfr⟩ := c.valid.exists_frame
  have c₁ : F.IsCo j fun s a => F.push (ι j (fr s)) (F.of j s a) :=
    ⟨by simp, fun s _ a x b y => by rw [of_add x y, map_add], fun s _ a _ x => by rw [of_null x, map_zero]⟩
  obtain ⟨σ, hσ⟩ := desc ((F.sys j).desc fun s a => F.push (ι j (fr s)) (F.of j s a)) fun γ => ext _ _ (by simp) (by simp) fun s n a k => by
    rw [mv γ k, c₁.desc_of (mem γ k), c₁.desc_of k, mv _ (mem γ k), mv _ k, hfr γ s n, c.valid.list_mul, ← c.valid.ρ_mul, inv_mul_cancel_right]
  have deg : Deg 0 σ := fun n => su.forall.2 fun x k => by
    rw [← show f j _ = f j x from ((m.isHom j).deg.map_part (F.cx.isDG j) (Y.isDG _) n x).trans (IsDifferentialGraded.part_self _ (FreeDiagramCells.mem_cast k)), hσ]
    exact Sys.mem_of_deg _ (fun s a k l => by rw [c₁.desc_of k]; exact (F.cx.isHom _).deg (Sys.of_mem l)) (IsDifferentialGraded.part_mem _ n x)
  have proj (δ : Γ j) : ∃ π : F.FamilyChains j →ₗ[ZMod p] Y.M (u.obj j), ∀ γ y, π (F.push (ι j γ) (σ y)) = if γ = δ then y else 0 := by
    have c₂ : F.IsCo j fun s a => (if fr s = δ⁻¹ then 1 else 0) • f j (F.of j s a) :=
      ⟨fun a => by rw [Fam.of, Sys.of_nil, m.map_zero, smul_zero], fun s _ a x b y => by rw [of_add x y, m.add, smul_add],
        fun s _ a _ x => by rw [of_null x, m.map_zero, smul_zero]⟩
    refine ⟨(F.sys j).desc fun s a => (if fr s = δ⁻¹ then 1 else 0) • f j (F.of j s a), fun γ => su.forall.2
      (ext _ _ (fun _ _ => by rw [m.add]; simp only [map_add]) (fun _ _ => by rw [m.add, ite_add_zero]) fun s n a k => ?_)⟩
    rw [hσ, c₁.desc_of k, mv _ k, mv _ (mem _ k), c.valid.list_mul, ← c.valid.ρ_mul, c₂.desc_of (mem _ k), hfr _ s n, ← mv _ k, inv]
    simp
  exact HomotopyColimitChains.IsColim.ho ⟨(q.fib j).isCover m fun _ _ k => su.forall.2 fun x => val (.star _) x ▸ k _ _,
    fun l k => (desc (l (.star _)) (k _ _)).imp fun μ e o x => (congrArg μ (val o x)).trans (e x)⟩
    (HomotopyColimitChains.free_of (X := F.cx.comap (q.fib j).w) (Y.isDG _) (o := fun _ : Unit => .star _) (fun _ => σ) (fun _ => ⟨0, deg⟩)
      (fun _ t => (proj t.2).imp fun π e _ γ y => (e γ y).trans (@if_congr _ _ _ (_) (_) _ _ _ _
        ⟨fun e => Sigma.ext rfl (heq_of_eq e), fun e => by rw [← e]⟩ rfl rfl))
      fun _ (S : Submodule (ZMod p) (F.FamilyChains j)) k => ind S.zero_mem (fun s n a x => by
        have : F.push (ι j (fr s)⁻¹) (σ (f j (F.of j s a))) ∈ S := k () (fr s)⁻¹ _
        rwa [hσ, c₁.desc_of x, mv _ x, mv _ (mem _ x), c.valid.list_inv, ← c.valid.ρ_mul, inv_mul_cancel, c.valid.ρ_one] at this)
        fun _ _ => S.add_mem)

end Fam
end ArtinAllFields.SphereSpectrum
