import Mathlib
noncomputable section
open scoped Classical
open Function
namespace ArtinSoluble.LocEuler.HerbrandAdditiveFunctions
abbrev IntegralGroupRing (Γ : Type) [Group Γ] : Type := MonoidAlgebra ℤ Γ
def o {Γ : Type} [Group Γ] : Γ →* IntegralGroupRing Γ := MonoidAlgebra.of ℤ Γ
def lS (Γ : Type) [Group Γ] (l : ℕ) (A : Type) [AddCommGroup A] [Module (IntegralGroupRing Γ) A] :
    Submodule (IntegralGroupRing Γ) A := LinearMap.range (l • (LinearMap.id : A →ₗ[IntegralGroupRing Γ] A))
section
variable {Γ X Y : Type} [Group Γ] [AddCommGroup X] [Module (IntegralGroupRing Γ) X] [AddCommGroup Y] [Module (IntegralGroupRing Γ) Y]
theorem mem_multiplesSubmodule₂ {l : ℕ} {y : Y} : y ∈ lS Γ l Y ↔ ∃ z, l • z = y := by simp [lS]
def mq (l : ℕ) (f : X →ₗ[IntegralGroupRing Γ] Y) : (X ⧸ lS Γ l X) →ₗ[IntegralGroupRing Γ] (Y ⧸ lS Γ l Y) :=
  (lS Γ l X).mapQ (lS Γ l Y) f fun x hx => by
    obtain ⟨z, rfl⟩ := mem_multiplesSubmodule₂.1 hx
    exact mem_multiplesSubmodule₂.2 ⟨f z, (map_nsmul f _ _).symm⟩

theorem lq (l : ℕ) (y : Y ⧸ lS Γ l Y) : l • y = 0 := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [← Submodule.mkQ_apply, ← map_nsmul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact mem_multiplesSubmodule₂.2 ⟨y, rfl⟩

theorem mapModMultiples_mk₂ (l : ℕ) (f : X →ₗ[IntegralGroupRing Γ] Y) (x : X) :
    mq l f (Submodule.Quotient.mk x) = Submodule.Quotient.mk (f x) := rfl

theorem quotient_mk_eq_iff_exists_nsmul₂ {l : ℕ} {x y : X} : (Submodule.Quotient.mk x : X ⧸ lS Γ l X) = Submodule.Quotient.mk y ↔
    ∃ z, l • z = x - y := by rw [Submodule.Quotient.eq, mem_multiplesSubmodule₂]


end


theorem card_mid {V W : Type} [AddCommGroup V] [AddCommGroup W] (g : V →+ W) :
    Nat.card V = Nat.card g.range * Nat.card g.ker := by
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup g.ker,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange g).toEquiv]

theorem fin_mid {U V W : Type} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W] (f : U →+ V)
    (g : V →+ W) (h : Exact f g) [Finite U] [Finite W] : Finite V := by
  haveI : Finite g.ker := Finite.of_surjective
    (fun u => (⟨f u, h.apply_apply_eq_zero u⟩ : g.ker)) fun x => by
      obtain ⟨u, hu⟩ := (h x).1 x.2
      exact ⟨u, Subtype.ext hu⟩
  apply Nat.finite_of_card_ne_zero
  rw [card_mid g]
  exact mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne'

theorem card_eq_mul_of_shortExact₂ {U V W : Type} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W] (f : U →+ V)
    (g : V →+ W) (hf : Injective f) (h : Exact f g) (hg : Surjective g) :
    Nat.card V = Nat.card U * Nat.card W := by
  rw [card_mid g, AddMonoidHom.range_eq_top.2 hg, AddSubgroup.card_top, h.addMonoidHom_ker_eq,
    mul_comm, ← Nat.card_congr (AddMonoidHom.ofInjective hf).toEquiv]

variable {Γ : Type} [Group Γ]

abbrev ModuleInvariant₂ (Γ : Type) [Group Γ] : Type 1 := ∀ (Y : Type) [AddCommGroup Y] [Module (IntegralGroupRing Γ) Y], ℤ

def IsAdditiveOnShortExact (l : ℕ) (d : ModuleInvariant₂ Γ) : Prop :=
  ∀ (X Y Z : Type) [AddCommGroup X] [Module (IntegralGroupRing Γ) X] [AddCommGroup Y] [Module (IntegralGroupRing Γ) Y]
    [AddCommGroup Z] [Module (IntegralGroupRing Γ) Z] (f : X →ₗ[IntegralGroupRing Γ] Y) (g : Y →ₗ[IntegralGroupRing Γ] Z), Finite Y →
    (∀ y : Y, l • y = 0) → Injective f → Exact f g → Surjective g → d Y = d X + d Z

def tS (Γ : Type) [Group Γ] (l : ℕ) (A : Type) [AddCommGroup A] [Module (IntegralGroupRing Γ) A] :
    Submodule (IntegralGroupRing Γ) A := LinearMap.ker (l • (LinearMap.id : A →ₗ[IntegralGroupRing Γ] A))

variable {l : ℕ} {d : ModuleInvariant₂ Γ} {X Y Z : Type} [AddCommGroup X] [Module (IntegralGroupRing Γ) X] [AddCommGroup Y]
  [Module (IntegralGroupRing Γ) Y] [AddCommGroup Z] [Module (IntegralGroupRing Γ) Z]

theorem mem_torsionBySubmodule₂ {y : Y} : y ∈ tS Γ l Y ↔ l • y = 0 := by simp [tS]
theorem lt (y : tS Γ l Y) : l • y = 0 := Subtype.ext (mem_torsionBySubmodule₂.1 y.2)

theorem IsAdditiveOnShortExact.sub (h : IsAdditiveOnShortExact l d) (Y : Type) [AddCommGroup Y] [Module (IntegralGroupRing Γ) Y] [Subsingleton Y] :
    d Y = 0 := by
  have := h Y Y Y LinearMap.id LinearMap.id inferInstance (fun _ => Subsingleton.elim _ _)
    injective_id (fun y => ⟨fun _ => ⟨y, rfl⟩, fun _ => Subsingleton.elim _ _⟩) surjective_id
  omega

theorem IsAdditiveOnShortExact.iso (h : IsAdditiveOnShortExact l d) (f : X →ₗ[IntegralGroupRing Γ] Y) (hf : Bijective f) [Finite Y]
    (hY : ∀ y : Y, l • y = 0) : d X = d Y := by
  have := h X Y PUnit f 0 inferInstance hY hf.1 (fun y => ⟨fun _ => hf.2 y, fun _ => rfl⟩)
    fun _ => ⟨0, rfl⟩
  rw [this, h.sub PUnit, add_zero]

theorem IsAdditiveOnShortExact.mid (h : IsAdditiveOnShortExact l d) (f : X →ₗ[IntegralGroupRing Γ] Y) (g : Y →ₗ[IntegralGroupRing Γ] Z) (e : Exact f g) [Finite Y]
    (hY : ∀ y : Y, l • y = 0) : d Y = d (LinearMap.range f) + d (LinearMap.range g) :=
  h _ _ _ (LinearMap.range f).subtype g.rangeRestrict inferInstance hY Subtype.val_injective
    (fun y => ⟨fun hy => ⟨⟨y, (e y).1 (congrArg Subtype.val hy)⟩, rfl⟩,
      by rintro ⟨⟨_, x, rfl⟩, rfl⟩; exact Subtype.ext (e.apply_apply_eq_zero x)⟩)
    g.surjective_rangeRestrict

theorem IsAdditiveOnShortExact.range_eq_of_injective (h : IsAdditiveOnShortExact l d) (f : X →ₗ[IntegralGroupRing Γ] Y) (hf : Injective f) [Finite Y]
    (hY : ∀ y : Y, l • y = 0) : d (LinearMap.range f) = d X :=
  (h.iso f.rangeRestrict ⟨fun _ _ e => hf (congrArg Subtype.val e), f.surjective_rangeRestrict⟩
    fun y => Subtype.ext (hY y)).symm

theorem IsAdditiveOnShortExact.range_eq_of_surjective (h : IsAdditiveOnShortExact l d) (f : X →ₗ[IntegralGroupRing Γ] Y) (hf : Surjective f) [Finite Y]
    (hY : ∀ y : Y, l • y = 0) : d (LinearMap.range f) = d Y :=
  h.iso (LinearMap.range f).subtype ⟨Subtype.val_injective, fun y => ⟨⟨y, hf y⟩, rfl⟩⟩ hY

def mt' (l : ℕ) (f : X →ₗ[IntegralGroupRing Γ] Y) : tS Γ l X →ₗ[IntegralGroupRing Γ] tS Γ l Y :=
  f.restrict fun x hx => mem_torsionBySubmodule₂.2 (by rw [← map_nsmul, mem_torsionBySubmodule₂.1 hx, map_zero])

theorem factor (p : X →ₗ[IntegralGroupRing Γ] Y) (m : X →ₗ[IntegralGroupRing Γ] Z) (hp : Surjective p)
    (h : ∀ x, p x = 0 → m x = 0) : ∃ δ : Y →ₗ[IntegralGroupRing Γ] Z, ∀ x, δ (p x) = m x :=
  ⟨(LinearMap.ker p).liftQ m h ∘ₗ (p.quotKerEquivOfSurjective hp).symm.toLinearMap, fun x => by
    simp; rfl⟩

theorem snake (l : ℕ) (f : X →ₗ[IntegralGroupRing Γ] Y) (g : Y →ₗ[IntegralGroupRing Γ] Z) (hf : Injective f) (e : Exact f g)
    (hg : Surjective g) : ∃ δ : tS Γ l Z →ₗ[IntegralGroupRing Γ] X ⧸ lS Γ l X,
      Injective (mt' l f) ∧ Exact (mt' l f) (mt' l g) ∧ Exact (mt' l g) δ ∧ Exact δ (mq l f) ∧
      Exact (mq l f) (mq l g) ∧ Surjective (mq l g) := by
  let W : Submodule (IntegralGroupRing Γ) (Y × X) :=
    LinearMap.ker (l • LinearMap.fst _ Y X - f ∘ₗ LinearMap.snd _ Y X)
  have hW : ∀ w : Y × X, w ∈ W ↔ l • w.1 = f w.2 := fun w => by simp [W, sub_eq_zero]
  have gf := e.apply_apply_eq_zero
  let p : W →ₗ[IntegralGroupRing Γ] tS Γ l Z := (g ∘ₗ LinearMap.fst _ Y X ∘ₗ W.subtype).codRestrict _ fun w =>
    mem_torsionBySubmodule₂.2 (by
      show l • g w.1.1 = 0
      rw [← map_nsmul, (hW _).1 w.2, gf])
  have hp : Surjective p := by
    rintro ⟨z, hz⟩
    obtain ⟨y, rfl⟩ := hg z
    obtain ⟨x, hx⟩ := (e (l • y)).1 (by rw [map_nsmul, mem_torsionBySubmodule₂.1 hz])
    exact ⟨⟨(y, x), (hW _).2 hx.symm⟩, rfl⟩
  obtain ⟨δ, hδ⟩ := factor p ((lS Γ l X).mkQ ∘ₗ LinearMap.snd _ Y X ∘ₗ W.subtype) hp (by
    rintro ⟨⟨y, x⟩, hw⟩ h
    obtain ⟨x', rfl⟩ := (e y).1 (congrArg Subtype.val h)
    exact (Submodule.Quotient.mk_eq_zero _).2 (mem_multiplesSubmodule₂.2 ⟨x', hf (by
      rw [map_nsmul]; exact (hW _).1 hw)⟩))
  have hδ' : ∀ w : W, δ (p w) = Submodule.Quotient.mk w.1.2 := hδ
  refine ⟨δ, fun a b h => Subtype.ext (hf (congrArg Subtype.val h)), fun y => ⟨fun h => ?_, ?_⟩,
    fun z => ⟨fun h => ?_, ?_⟩, fun x => ⟨fun h => ?_, ?_⟩, fun y => ⟨fun h => ?_, ?_⟩, fun z => ?_⟩
  · obtain ⟨x, hx⟩ := (e y).1 (congrArg Subtype.val h)
    exact ⟨⟨x, mem_torsionBySubmodule₂.2 (hf (by rw [map_nsmul, hx, mem_torsionBySubmodule₂.1 y.2, map_zero]))⟩, Subtype.ext hx⟩
  · rintro ⟨x, rfl⟩
    exact Subtype.ext (gf x)
  · obtain ⟨⟨⟨y, x⟩, hw⟩, rfl⟩ := hp z
    rw [hδ', Submodule.Quotient.mk_eq_zero, mem_multiplesSubmodule₂] at h
    obtain ⟨x', hx'⟩ := h
    have hx' : l • x' = x := hx'
    have hw' : l • y = f x := (hW _).1 hw
    refine ⟨⟨y - f x', mem_torsionBySubmodule₂.2 (by rw [smul_sub, ← map_nsmul, hx', hw', sub_self])⟩,
      Subtype.ext ?_⟩
    show g (y - f x') = g y
    rw [map_sub, gf, sub_zero]
  · rintro ⟨y, rfl⟩
    exact hδ' ⟨(y, 0), (hW _).2 (by simpa using mem_torsionBySubmodule₂.1 y.2)⟩
  · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [mapModMultiples_mk₂, Submodule.Quotient.mk_eq_zero, mem_multiplesSubmodule₂] at h
    obtain ⟨y, hy⟩ := h
    exact ⟨_, hδ' ⟨(y, x), (hW _).2 hy⟩⟩
  · rintro ⟨z, rfl⟩
    obtain ⟨w, rfl⟩ := hp z
    rw [hδ', mapModMultiples_mk₂, Submodule.Quotient.mk_eq_zero, mem_multiplesSubmodule₂]
    exact ⟨_, (hW _).1 w.2⟩
  · obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [mapModMultiples_mk₂, Submodule.Quotient.mk_eq_zero, mem_multiplesSubmodule₂] at h
    obtain ⟨z, hz⟩ := h
    obtain ⟨y', rfl⟩ := hg z
    obtain ⟨x, hx⟩ := (e (y - l • y')).1 (by rw [map_sub, map_nsmul, hz, sub_self])
    exact ⟨Submodule.Quotient.mk x, by rw [mapModMultiples_mk₂, quotient_mk_eq_iff_exists_nsmul₂, hx]; exact ⟨-y', by rw [smul_neg]; abel⟩⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [mapModMultiples_mk₂, mapModMultiples_mk₂, gf]; rfl
  · obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    obtain ⟨y, rfl⟩ := hg z
    exact ⟨Submodule.Quotient.mk y, rfl⟩

def HasFiniteQuotientAndTorsion (Γ : Type) [Group Γ] (l : ℕ) (A : Type) [AddCommGroup A] [Module (IntegralGroupRing Γ) A] : Prop :=
  Finite (A ⧸ lS Γ l A) ∧ Finite (tS Γ l A)
def hh (l : ℕ) (d : ModuleInvariant₂ Γ) : ModuleInvariant₂ Γ := fun A _ _ => d (A ⧸ lS Γ l A) - d (tS Γ l A)

theorem HasFiniteQuotientAndTorsion.mid (f : X →ₗ[IntegralGroupRing Γ] Y) (g : Y →ₗ[IntegralGroupRing Γ] Z) (hf : Injective f)
    (e : Exact f g) (hg : Surjective g) (hX : HasFiniteQuotientAndTorsion Γ l X) (hZ : HasFiniteQuotientAndTorsion Γ l Z) : HasFiniteQuotientAndTorsion Γ l Y := by
  obtain ⟨δ, -, h2, -, -, h5, -⟩ := snake l f g hf e hg
  obtain ⟨_, _⟩ := hX
  obtain ⟨_, _⟩ := hZ
  exact ⟨fin_mid (mq l f).toAddMonoidHom (mq l g).toAddMonoidHom h5,
    fin_mid (mt' l f).toAddMonoidHom (mt' l g).toAddMonoidHom h2⟩

theorem IsAdditiveOnShortExact.add (h : IsAdditiveOnShortExact l d) (f : X →ₗ[IntegralGroupRing Γ] Y) (g : Y →ₗ[IntegralGroupRing Γ] Z) (hf : Injective f)
    (e : Exact f g) (hg : Surjective g) (hX : HasFiniteQuotientAndTorsion Γ l X) (hZ : HasFiniteQuotientAndTorsion Γ l Z) :
    hh l d Y = hh l d X + hh l d Z := by
  obtain ⟨_, _⟩ := hX.mid f g hf e hg hZ
  obtain ⟨δ, h1, h2, h3, h4, h5, h6⟩ := snake l f g hf e hg
  obtain ⟨_, _⟩ := hX
  obtain ⟨_, _⟩ := hZ
  have a1 := h.range_eq_of_injective _ h1 lt
  have a2 := h.mid _ _ h2 lt
  have a3 := h.mid _ _ h3 lt
  have a4 := h.mid _ _ h4 (lq l)
  have a5 := h.mid _ _ h5 (lq l)
  have a6 := h.range_eq_of_surjective _ h6 (lq l)
  unfold hh
  omega

theorem hasFiniteQuotientAndTorsion_of_finite [Finite X] : HasFiniteQuotientAndTorsion Γ l X :=
  ⟨Finite.of_surjective _ (Submodule.Quotient.mk_surjective _), inferInstance⟩

theorem IsAdditiveOnShortExact.hsub (h : IsAdditiveOnShortExact l d) (h1 : ∀ x : X, ∃ y, l • y = x) (h2 : ∀ x : X, l • x = 0 → x = 0) :
    HasFiniteQuotientAndTorsion Γ l X ∧ hh l d X = 0 := by
  haveI : Subsingleton (X ⧸ lS Γ l X) :=
    Submodule.Quotient.subsingleton_iff.2 (eq_top_iff.2 fun x _ => mem_multiplesSubmodule₂.2 (h1 x))
  haveI : Subsingleton (tS Γ l X) := ⟨fun a b => Subtype.ext
    ((h2 _ (mem_torsionBySubmodule₂.1 a.2)).trans (h2 _ (mem_torsionBySubmodule₂.1 b.2)).symm)⟩
  exact ⟨⟨inferInstance, inferInstance⟩, by unfold hh; rw [h.sub, h.sub, sub_zero]⟩

theorem IsAdditiveOnShortExact.hkill (h : IsAdditiveOnShortExact l d) [Finite X] (h1 : ∀ x : X, l • x = 0) : hh l d X = 0 := by
  haveI := (hasFiniteQuotientAndTorsion_of_finite (Γ := Γ) (l := l) (X := X)).1
  have a := h.iso (lS Γ l X).mkQ ⟨(injective_iff_map_eq_zero _).2 fun x hx => by
    obtain ⟨y, rfl⟩ := mem_multiplesSubmodule₂.1 ((Submodule.Quotient.mk_eq_zero _).1 hx)
    exact h1 y, Submodule.mkQ_surjective _⟩ (lq l)
  have b := h.iso (tS Γ l X).subtype ⟨Subtype.val_injective, fun x => ⟨⟨x, mem_torsionBySubmodule₂.2 (h1 x)⟩, rfl⟩⟩ h1
  unfold hh
  omega

theorem IsAdditiveOnShortExact.hfin (h : IsAdditiveOnShortExact l d) (n : ℕ) : ∀ (X : Type) [AddCommGroup X] [Module (IntegralGroupRing Γ) X] [Finite X],
    Nat.card X = n → hh l d X = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro X _ _ _ hn
  by_cases ht : lS Γ l X = ⊤
  · have h1 : Surjective fun x : X => l • x := fun x => mem_multiplesSubmodule₂.1 (ht ▸ Submodule.mem_top)
    exact (h.hsub h1 fun x hx => (Finite.injective_iff_surjective.2 h1)
      (hx.trans (nsmul_zero l).symm)).2
  · haveI := (hasFiniteQuotientAndTorsion_of_finite (Γ := Γ) (l := l) (X := X)).1
    rw [h.add (lS Γ l X).subtype (lS Γ l X).mkQ Subtype.val_injective
      (LinearMap.exact_subtype_mkQ _) (Submodule.mkQ_surjective _) hasFiniteQuotientAndTorsion_of_finite hasFiniteQuotientAndTorsion_of_finite,
      h.hkill (X := X ⧸ lS Γ l X) (lq l), ih _ ?_ _ rfl, add_zero]
    rw [← hn]
    exact Finite.card_subtype_lt (by
      by_contra hc
      exact ht (eq_top_iff.2 fun x _ => by_contra fun hx => hc ⟨x, hx⟩) : ∃ x, x ∉ lS Γ l X).choose_spec

end ArtinSoluble.LocEuler.HerbrandAdditiveFunctions
