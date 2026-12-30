import Gln.GaussianModel.Cohomology.Classes.BaseChange.Sheaf
import Gln.GaussianModel.Cohomology.Classes.Sheaf.CohomologyInDegree

noncomputable section
namespace RamanujanBound.Variety.Rep
open CategoryTheory Function GaussianCohomology Finset

variable {k K : Type} [Field k] [Field K] {X : Variety k} {Y : Variety K} {Λ Λ' N U : Type} [Ring Λ] [Algebra k Λ] [Ring Λ'] [Algebra K Λ']
  [Ring N] [Algebra k N] [Ring U] [Algebra k U] {E F G : X.Rep Λ} {g h : X.G}

namespace KoszulParts
variable (E) {σ : Type} [Fintype σ] (s : σ → X.Form) (g : X.G) (p : ℕ)

abbrev C := ∀ T : {T : Finset σ // #T = p}, E.Part (g + ∑ i ∈ T.1, (s i).deg)

variable {E s g p} in
def vals (c : C E s g p) : E.toMod.koszul s p := fun T => (c T).val

variable {E s g p} in
theorem mem_iff {x : E.toMod.koszul s p} : x ∈ (E.toMod.koszul s p).deg g ↔ ∃ c : C E s g p, vals c = x :=
  Mod.mem_pi.trans ⟨fun h => ⟨fun T => ⟨_, h T⟩, rfl⟩, fun ⟨c, e⟩ T => e ▸ (c T).mem⟩

variable {E s g p} in
theorem vals_injective : Injective (vals : C E s g p → _) := fun _ _ e => funext fun T => Part.ext (congrFun e T)

variable [LinearOrder σ]

def d : C E s g p →ₗ[Λ] C E s g (p + 1) where
  toFun c T := ⟨E.toMod.koszulD s p (vals c) T, Mod.mem_pi.1 ((E.toMod.koszulD s p).map_mem (mem_iff.2 ⟨c, rfl⟩)) T⟩
  map_add' b c := vals_injective ((E.toMod.koszulD s p).hom.map_add (vals b) (vals c))
  map_smul' r c := vals_injective (Mod.koszulD_koszulMap (E.op r) (vals c))

theorem zero_iff : E.KoszulExact s 0 g ↔ Injective (d E s g 0) := by
  refine ⟨fun H => (injective_iff_map_eq_zero _).2 fun c z => ?_, fun H x hx z => ?_⟩
  · obtain ⟨b, e⟩ := H _ (Mod.mem_koszul.1 (mem_iff.2 ⟨c, rfl⟩)) (Mod.koszulD_eq_zero.1 (congrArg vals z))
    exact vals_injective ((one_smul X.A _).symm.trans (Mod.smul_eq_zero_of_d (e.trans (one_smul ..).symm)))
  · obtain ⟨_, m, rfl⟩ := hx.exists_pad
    obtain ⟨c, rfl⟩ := mem_iff.1 m
    obtain rfl : c = 0 := (injective_iff_map_eq_zero _).1 H c (vals_injective (Mod.koszulD_eq_zero.2 z))
    exact ⟨0, (map_zero _).trans (map_zero (E.toMod.pad s 0)).symm⟩

theorem d_d (c : C E s g p) : d E s g (p + 1) (d E s g p c) = 0 := vals_injective (Mod.koszulD_koszulD (vals c))

theorem succ_iff : E.KoszulExact s (p + 1) g ↔ Exact (d E s g p) (d E s g (p + 1)) := by
  refine ⟨fun H c => ⟨fun z => ?_, fun ⟨b, e⟩ => e ▸ d_d E s g p b⟩, fun H x hx z => ?_⟩
  · obtain ⟨b, e⟩ := H _ (Mod.mem_koszul.1 (mem_iff.2 ⟨c, rfl⟩)) (Mod.koszulD_eq_zero.1 (congrArg vals z))
    obtain ⟨_, m, e⟩ := Mod.exists_preimage (E.toMod.koszulD s p) (mem_iff.2 ⟨c, rfl⟩)
      (by simpa only [one_smul] using Mod.exists_koszulD (e.trans (one_smul X.A _).symm))
    obtain ⟨b, rfl⟩ := mem_iff.1 m
    exact ⟨b, vals_injective e⟩
  · obtain ⟨_, m, rfl⟩ := hx.exists_pad
    obtain ⟨c, rfl⟩ := mem_iff.1 m
    obtain ⟨b, rfl⟩ := (H c).1 (vals_injective (Mod.koszulD_eq_zero.2 z))
    exact ⟨_, (Mod.pad_koszulD (vals b)).symm⟩

end KoszulParts

open KoszulParts in
theorem IsMap.koszulExact {φ : Λ →ₐ[k] N} {E' : X.Rep N} {u : E.toMod ⟶ E'.toMod} (c : IsMap φ E E' u) {σ : Type} [Fintype σ] [LinearOrder σ]
    {s : σ → X.Form} (e : ∀ p, E.KoszulExact s p g) (pr : ∀ T : Finset σ, Module.Projective Λ (E.Part (g + ∑ i ∈ T, (s i).deg))) (p : ℕ) :
    E'.KoszulExact s p g := by
  have _ (p) : Module.Projective Λ (C E s g p) := .of_equiv DFinsupp.linearEquivFunOnFintype
  let j (p) : C E s g p →ₛₗ[(φ : Λ →+* N)] C E' s g p :=
    ⟨⟨fun x T => c.part _ (x T), fun _ _ => funext fun _ => map_add ..⟩, fun r x => funext fun T => (c.part _).map_smulₛₗ r (x T)⟩
  have i (p) : Induces (φ : Λ →+* N) (j p) := (IsInduced.pi (fun _ => c.induced _) fun _ _ => rfl).induces
  have w (p x) : d E' s g p (j p x) = j _ (d E s g p x) := vals_injective (Mod.koszulD_koszulMap u (vals x))
  have con := exists_contraction (C := C E s g) (fun p => d E s g p) (fun p => (succ_iff E s g p).1 (e _)) (n := Fintype.card σ) fun p l =>
    ⟨fun _ _ => funext fun T => absurd (T.2 ▸ card_le_univ T.1) l.not_ge⟩
  clear_value j
  cases p with
  | zero =>
    obtain ⟨a, b, h⟩ := con 0
    obtain ⟨a', ha⟩ := (i _).exists_map (i _) a
    have l (x) : a (d E s g 0 x) = x := (zero_iff E s g).1 (e 0) (by simpa only [d_d, map_zero, add_zero] using h (d E s g 0 x))
    exact (zero_iff E' s g).2 (LinearMap.injective_of_comp_eq_id _ a' ((i 0).hom_ext fun x => by rw [LinearMap.comp_apply, w, ha, l]; rfl))
  | succ p =>
    obtain ⟨a, b, h⟩ := con p
    obtain ⟨a', ha⟩ := (i _).exists_map (i _) a
    obtain ⟨b', hb⟩ := (i _).exists_map (i _) b
    have l : d E' s g p ∘ₗ a' + b' ∘ₗ d E' s g (p + 1) = .id := (i _).hom_ext fun x => by
      simp only [LinearMap.add_apply, LinearMap.comp_apply, w, ha, hb, ← map_add, h, LinearMap.id_apply]
    exact (succ_iff E' s g p).2 fun x => ⟨fun z => ⟨a' x, by simpa [z] using congr($l x)⟩, fun ⟨y, e⟩ => e ▸ d_d E' s g p y⟩

theorem IsMap.regular {φ : Λ →ₐ[k] N} {E' : X.Rep N} {u : E.toMod ⟶ E'.toMod} (c : IsMap φ E E' u) (hh : X.Polarises h) (hg : X.Generated h)
    (r : E.Regular h g) (p : ∀ n : ℕ, Module.Projective Λ (E.Part (g + n • h))) : E'.Regular h g := by
  obtain ⟨_, S, rfl⟩ := hg.exists_fin
  refine (Mod.regular_iff S hh).2 fun n => c.koszulExact ((Mod.regular_iff S hh).1 r n) fun T => ?_
  rw [show g + n • S.deg + ∑ i ∈ T, (S.form i).deg = g + (n + #T) • S.deg by simp [add_smul, add_assoc]]
  exact p _

theorem RegularFrom.map' (r : E.RegularFrom h g) (hh : X.Polarises h) (hg : X.Generated h) (φ : Λ →ₐ[k] N) :
    (E.map φ).RegularFrom h g ∧ ∀ n : ℕ, ∃ j : (E.H 0).Part (g + n • h) →ₛₗ[(φ : Λ →+* N)] ((E.map φ).H 0).Part (g + n • h), IsInduced j := by
  have c := (E.H 0).isMap φ
  have l := ((like_H E).map φ).symm
  have good := c.regular hh hg (fun n => (r n).good) fun n => (r n).projective
  refine ⟨fun n => ?_, fun n => ?_⟩
  · have ⟨_, _, _⟩ := r n
    exact l.fine (.of_good (good n) (c.induced _).finite (c.induced _).projective)
  · let e := LinearEquiv.ofBijective _ (bijective_toCohomology_part (good n)) ≪≫ₗ (l.nonempty_cohomology_part_equiv 0 _).some
    exact ⟨e.toLinearMap.comp (c.part _), (c.induced _).congr (.refl ..) e fun _ => rfl⟩

theorem Short.map' (s : E.Short F G) (hh : X.Ample h) (a : E.RegularFrom h g) (b : G.RegularFrom h g) (φ : Λ →ₐ[k] N) :
    (E.map φ).Short (F.map φ) (G.map φ) := by
  obtain ⟨A, B, C, p, q, l₁, l₂, l₃, H⟩ : ∃ (A B C : X.Rep Λ) (p : A ⟶ B) (q : B ⟶ C), E.Like A ∧ F.Like B ∧ G.Like C ∧ ∀ d, E.Fine d → G.Fine d →
      Module.Projective Λ (C.Part d) ∧ Injective (p.part d) ∧ Exact (p.part d) (q.part d) ∧ Surjective (q.part d) := by
    obtain ⟨p, q, s⟩ := s.exists_shortExact
    refine ⟨_, _, _, p, q, like_H E, like_H F, like_H G, fun d a b => ?_⟩
    have good : (F.H 0).Good d := .of (fun m _ t => (X.torsion_H F).le t) (fun c _ => (X.toH_H_bijective F).2 c) fun i =>
      s.bot₂ (f := p.mod) (g := q.mod) (a.good.higher i) (b.good.higher i)
    refine ⟨b.projective, part_injective ((injective_iff_map_eq_zero _).2 fun m z => (X.torsion_H E).le (s.inj m z)) d, fun y => ⟨fun z => ?_, ?_⟩, fun z => ?_⟩
    · obtain ⟨m, hm, e⟩ := Mod.Good.exact (f := p.mod) (g := q.mod) s a.good good y.2 congr(($z).val)
      exact ⟨⟨m, hm⟩, Part.ext e⟩
    · rintro ⟨x, rfl⟩
      exact Part.ext ((X.torsion_H G).le (s.comp x.val))
    · obtain ⟨m, hm, e⟩ := Mod.Good.surjOn (f := p.mod) (g := q.mod) s (a.good.higher 0) good b.good z.2
      exact ⟨⟨m, hm⟩, Part.ext e⟩
  obtain ⟨p', hp⟩ := (A.isMap φ).exists_hom (B.isMap φ) p
  obtain ⟨q', hq⟩ := (B.isMap φ).exists_hom (C.isMap φ) q
  refine (Short.of_ray (g := g) p' q' hh fun n => ?_).congr (l₁.map φ).symm (l₂.map φ).symm (l₃.map φ).symm
  obtain ⟨_, m, e, o⟩ := H _ (a n) (b n)
  generalize g + n • h = d at *
  have i (A : X.Rep Λ) := (A.isMap φ).induced d
  have wp (x) : p'.part d ((A.isMap φ).part d x) = (B.isMap φ).part d (p.part d x) := Part.ext (hp x.val)
  have wq (x) : q'.part d ((B.isMap φ).part d x) = (C.isMap φ).part d (q.part d x) := Part.ext (hq x.val)
  refine ⟨?_, (i A).right_exact (i B) (i C) wp wq e o, (i B).surjective (i C) wq o⟩
  obtain ⟨r, hr⟩ := (e.splitInjectiveEquiv o).symm (e.splitSurjectiveEquiv m ⟨_, (Module.projective_lifting_property _ .id o).choose_spec⟩)
  obtain ⟨r', hr'⟩ := (i B).induces.exists_map (i A).induces r
  exact LinearMap.injective_of_comp_eq_id _ r' ((i A).hom_ext fun x => by rw [LinearMap.comp_apply, wp, hr']; exact congrArg _ congr($hr x))

end RamanujanBound.Variety.Rep
