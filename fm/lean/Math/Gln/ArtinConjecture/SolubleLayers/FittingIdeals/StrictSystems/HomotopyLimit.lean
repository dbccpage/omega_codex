import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.StrictSystems.TwoTermComplexes

namespace ArtinSoluble.R.T2
open Filter Function
variable {A : Type} [CommRing A] {D D' D'' : Type} [Preorder D] [Preorder D'] [Preorder D'']

structure Diag (A : Type) [CommRing A] (D : Type) [Preorder D] where
  obj : D → T2 A
  res : ∀ {a b}, a ≤ b → (obj a).Hom (obj b)
  res_c : ∀ {a b c} (h : a ≤ b) (h' : b ≤ c) x, (res h').c ((res h).c x) = (res (h.trans h')).c x
  res_z : ∀ {a b c} (h : a ≤ b) (h' : b ≤ c) x, (res h').z ((res h).z x) = (res (h.trans h')).z x

namespace Diag
variable (N : Diag A D)

abbrev HolimCochains : Type := ∀ a, (N.obj a).C

def HolimCocycles : Submodule A ((∀ a, (N.obj a).Z) × ∀ a b, PLift (a ≤ b) → (N.obj b).C) where
  carrier := {z | (∀ a b h, (N.obj b).d (z.2 a b ⟨h⟩) = (N.res h).z (z.1 a) - z.1 b) ∧
    ∀ a b c (h : a ≤ b) (h' : b ≤ c), (N.res h').c (z.2 a b ⟨h⟩) = z.2 a c ⟨h.trans h'⟩ - z.2 b c ⟨h'⟩}
  zero_mem' := by simp
  add_mem' hx hy := ⟨fun a b h => by simp [hx.1, hy.1]; abel, fun a b c h h' => by simp [hx.2, hy.2]; abel⟩
  smul_mem' r x hx := ⟨fun a b h => by simp [hx.1, smul_sub], fun a b c h h' => by simp [hx.2, smul_sub]⟩

def d : N.HolimCochains →ₗ[A] N.HolimCocycles where
  toFun c := ⟨(fun a => (N.obj a).d (c a), fun a b h => (N.res h.1).c (c a) - c b), by simp [T2.Hom.comm], by simp [N.res_c]⟩
  map_add' x y := by ext <;> simp; abel
  map_smul' r x := by ext <;> simp [smul_sub]

@[simp] theorem d_fst (c a) : (N.d c).1.1 a = (N.obj a).d (c a) := rfl
@[simp] theorem d_snd (c a b h) : (N.d c).1.2 a b ⟨h⟩ = (N.res h).c (c a) - c b := rfl

@[reducible] def ho : T2 A := { C := N.HolimCochains, Z := N.HolimCocycles, d := N.d }

def π (a : D) : N.ho.Hom (N.obj a) := ⟨.proj a, .proj a ∘ₗ .fst _ _ _ ∘ₗ N.HolimCocycles.subtype, fun _ => rfl⟩

def IsQuasiIsoDiagram : Prop := ∀ ⦃a b⦄ (h : a ≤ b), (N.res h).IsQuasiIso

namespace IsQuasiIsoDiagram
variable {N} (hN : N.IsQuasiIsoDiagram) [IsDirectedOrder D]
include hN

theorem uniq {a} {x y : (N.obj a).C} (h : (N.obj a).d x = (N.obj a).d y)
    (h' : ∀ᶠ v in atTop, ∀ l : a ≤ v, (N.res l).c x = (N.res l).c y) : x = y := by
  have : Nonempty D := ⟨a⟩
  obtain ⟨v, hv, l⟩ := (h'.and (eventually_ge_atTop a)).exists
  exact sub_eq_zero.1 ((hN l).inj _ (by simp [h]) (by simp [hv]))

theorem inj (o : D) {c} (h : N.d c = 0) (h0 : c o = 0) : c = 0 := by
  have e a b (l : a ≤ b) : (N.res l).c (c a) = c b := sub_eq_zero.1 (congrArg (·.1.2 a b ⟨l⟩) h)
  refine funext fun a => hN.uniq (by simpa using congrArg (·.1.1 a) h) ?_
  filter_upwards [eventually_ge_atTop o] with v l l'
  rw [e, ← e _ _ l, h0]; simp

theorem mid (o : D) {z : N.HolimCocycles} (h : z.1.1 o = 0) : ∃ c, N.d c = z ∧ c o = 0 := by
  have (a : D) : ∃ c, (N.obj a).d c = z.1.1 a ∧ ∀ᶠ v in atTop, ∃ l', ∀ l, (N.res l).c c = z.1.2 a v ⟨l⟩ - z.1.2 o v ⟨l'⟩ := by
    obtain ⟨b, l, l'⟩ := exists_ge_ge a o
    obtain ⟨c, hc, e⟩ := (hN l).mid (z.1.1 a) (z.1.2 a b ⟨l⟩ - z.1.2 o b ⟨l'⟩) (by simp [z.2.1, h])
    exact ⟨c, hc, (eventually_ge_atTop b).mono fun v k => ⟨l'.trans k, fun _ => by rw [← N.res_c l k, e]; simp [z.2.2]⟩⟩
  choose c hc e using this
  refine ⟨c, ?_, hN.uniq (by simp [hc, h]) ((e o).mono fun v ⟨_, h⟩ l => by simp [h])⟩
  ext a b ⟨l⟩
  · exact hc a
  · refine hN.uniq (by simp [← T2.Hom.comm, hc, z.2.1]) ?_
    filter_upwards [e a, e b] with v ⟨_, ha⟩ ⟨_, hb⟩ k
    simp [N.res_c, ha, hb, z.2.2]

theorem surj (o : D) (z₀ : (N.obj o).Z) : ∃ z : N.HolimCocycles, z.1.1 o = z₀ := by
  have (a : D) : ∃ (b : D) (l : a ≤ b) (l' : o ≤ b), ∃ z y, (N.res l).z z = (N.res l').z z₀ + (N.obj b).d y ∧
      (a = o → HEq z z₀) := by
    by_cases h : a = o
    · subst h; exact ⟨a, le_rfl, le_rfl, z₀, 0, by simp⟩
    · obtain ⟨b, l, l'⟩ := exists_ge_ge a o
      exact ⟨b, l, l', by simpa [h] using (hN l).surj ((N.res l').z z₀)⟩
  choose U l l' z y hy hz using this
  have dy a v (k : U a ≤ v) : (N.obj v).d ((N.res k).c (y a)) =
      (N.res ((l a).trans k)).z (z a) - (N.res ((l' a).trans k)).z z₀ := by
    rw [← N.res_z (l a) k, hy]; simp [N.res_z, T2.Hom.comm]
  have (a b : D) (h : a ≤ b) : ∃ x, (N.obj b).d x = (N.res h).z (z a) - z b ∧
      ∀ᶠ v in atTop, ∃ (i : U a ≤ v) (j : U b ≤ v), ∀ k, (N.res k).c x = (N.res i).c (y a) - (N.res j).c (y b) := by
    obtain ⟨w, i, j⟩ := exists_ge_ge (U a) (U b)
    obtain ⟨x, hx, e⟩ := (hN ((l b).trans j)).mid ((N.res h).z (z a) - z b) ((N.res i).c (y a) - (N.res j).c (y b))
      (by simp [dy, N.res_z])
    exact ⟨x, hx, (eventually_ge_atTop w).mono fun v k => ⟨i.trans k, j.trans k, fun _ => by
      rw [← N.res_c ((l b).trans j) k, e]; simp [N.res_c]⟩⟩
  choose x hx e using this
  refine ⟨⟨(z, fun a b h => x a b h.1), hx, fun a b c h h' => hN.uniq (by simp [← T2.Hom.comm, hx, N.res_z]) ?_⟩, eq_of_heq (hz o rfl)⟩
  filter_upwards [e a b h, e b c h', e a c (h.trans h')] with v ⟨_, _, e1⟩ ⟨_, _, e2⟩ ⟨_, _, e3⟩ k
  simp [N.res_c, e1, e2, e3]

theorem π (o : D) : (N.π o).IsQuasiIso where
  inj _ := hN.inj o
  mid z c (h : z.1.1 o = _) := by
    classical
    obtain ⟨x, hx, h0⟩ := hN.mid o (z := z - N.d (Pi.single o c)) (by simp [h])
    exact ⟨x + Pi.single o c, by simp [hx], by simp [Diag.π, h0]⟩
  surj z := (hN.surj o z).imp fun _ h => ⟨0, by simpa [Diag.π]⟩

end IsQuasiIsoDiagram

variable (𝓕 : Filter D)

def null : Submodule A N.HolimCochains where
  carrier := {c | ∀ᶠ a in 𝓕, c a = 0}
  zero_mem' := by simp
  add_mem' hx hy := (Eventually.and hx hy).mono fun a h => by simp [h]
  smul_mem' r x hx := Eventually.mono hx fun a h => by simp [h]

def germ : T2 A where
  C := N.HolimCochains ⧸ N.null 𝓕
  Z := N.HolimCocycles ⧸ (N.null 𝓕).map N.d
  d := Submodule.mapQ _ _ N.d (Submodule.le_comap_map _ _)

def toGerm : N.ho.Hom (N.germ 𝓕) := ⟨Submodule.mkQ _, Submodule.mkQ _, fun _ => rfl⟩

theorem surjC : Surjective (N.toGerm 𝓕).c := Submodule.mkQ_surjective _
theorem toGerm_cocycle_surjective : Surjective (N.toGerm 𝓕).z := Submodule.mkQ_surjective _
theorem toGerm_cochain_eq_zero_iff (c : N.HolimCochains) : (N.toGerm 𝓕).c c = 0 ↔ ∀ᶠ a in 𝓕, c a = 0 := Submodule.Quotient.mk_eq_zero _
theorem toGerm_cocycle_eq_zero_iff (z : N.HolimCocycles) : (N.toGerm 𝓕).z z = 0 ↔ ∃ c : N.HolimCochains, (∀ᶠ a in 𝓕, c a = 0) ∧ N.d c = z :=
  Submodule.Quotient.mk_eq_zero _

variable {N} in
theorem IsQuasiIsoDiagram.toGerm (hN : N.IsQuasiIsoDiagram) [IsDirectedOrder D] [𝓕.NeBot] : (N.toGerm 𝓕).IsQuasiIso where
  inj c h h' := ((N.toGerm_cochain_eq_zero_iff 𝓕 c).1 h').exists.elim fun o => hN.inj o h
  mid z := (N.surjC 𝓕).forall.2 fun c h => by
    obtain ⟨n, hn, e⟩ := (N.toGerm_cocycle_eq_zero_iff 𝓕 (z - N.d c)).1 (by rw [map_sub, h]; exact sub_self _)
    exact ⟨n + c, by simp [e], by simp [(N.toGerm_cochain_eq_zero_iff 𝓕 n).2 hn]⟩
  surj z := (N.toGerm_cocycle_surjective 𝓕 z).imp fun _ h => ⟨0, by simpa⟩

structure Hom (m : D' →o D) (N : Diag A D) (N' : Diag A D') where
  app : ∀ a, (N.obj (m.1 a)).Hom (N'.obj a)
  res_c : ∀ {a b} (h : a ≤ b) x, (N'.res h).c ((app a).c x) = (app b).c ((N.res (m.2 h)).c x)
  res_z : ∀ {a b} (h : a ≤ b) x, (N'.res h).z ((app a).z x) = (app b).z ((N.res (m.2 h)).z x)

variable {N 𝓕} {𝓕' : Filter D'} {N' : Diag A D'} {m : D' →o D} (f : Hom m N N')

def Hom.ho : N.ho.Hom N'.ho where
  c := .pi fun a => (f.app a).c ∘ₗ .proj (m.1 a)
  z :=
    { toFun z := ⟨(fun a => (f.app a).z (z.1.1 _), fun a b h => (f.app b).c (z.1.2 _ _ ⟨m.2 h.1⟩)),
        fun a b h => by simp only [← T2.Hom.comm, z.2.1, f.res_z, map_sub],
        fun a b c h h' => by simp only [z.2.2, f.res_c, map_sub]⟩
      map_add' x y := by ext <;> exact map_add _ _ _
      map_smul' r x := by ext <;> exact map_smul _ _ _ }
  comm c := by
    ext a b ⟨h⟩
    · exact (f.app a).comm _
    · exact (map_sub _ _ _).trans (congrArg (· - _) (f.res_c h _).symm)

def Hom.germ (hm : Tendsto m.1 𝓕' 𝓕) : (N.germ 𝓕).Hom (N'.germ 𝓕') :=
  have h (c : N.HolimCochains) (hc : ∀ᶠ a in 𝓕, c a = 0) : ∀ᶠ a in 𝓕', f.ho.c c a = 0 :=
    (hm.eventually hc).mono fun a e => (congrArg (f.app a).c e).trans (map_zero _)
  { c := Submodule.mapQ _ _ f.ho.c h
    z := Submodule.mapQ _ _ f.ho.z (by rintro _ ⟨c, hc, rfl⟩; exact ⟨_, h c hc, (f.ho.comm c).symm⟩)
    comm := (N.surjC 𝓕).forall.2 fun c => congrArg (N'.toGerm 𝓕').z (f.ho.comm c) }

theorem holimCocycles_ext {x y : N.HolimCocycles} (h : ∀ a, x.1.1 a = y.1.1 a) (h' : ∀ a b l, x.1.2 a b ⟨l⟩ = y.1.2 a b ⟨l⟩) : x = y := by
  ext a b ⟨l⟩; exacts [h _, h' _ _ _]

end Diag
end ArtinSoluble.R.T2
