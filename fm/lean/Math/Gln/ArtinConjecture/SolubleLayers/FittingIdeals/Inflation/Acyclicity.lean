import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Inflation.SpectralSequence
namespace ArtinSoluble.R
open DiscreteCohomology Setting LinearMap
variable {p : ℕ} [Fact p.Prime] {D : Setting p} [D.Strict] {A : Type} [CommRing A] {T : D.Tower} {lam : ℤ_[p]ˣ} {B : D.Layer}

namespace Bounds
theorem res_eq_zero {G ι J K : Type} [Group G] [Preorder ι] [Finite K] (M : Sys A G ι) {T : Dir ι} {L} (hL : L ∈ T.set)
    (π : J → K) (x : J → M.obj L) (hπ : ∀ i j, π i = π j → x i = x j) (h : ∀ i, M.of T L (x i) = 0) :
    ∃ L' ∈ T.set, L ≤ L' ∧ ∀ L'', L' ≤ L'' → ∀ (l : L ≤ L'') i, M.res l (x i) = 0 := by
  choose N hN l e using fun i => (M.of_eq_zero hL).1 (h i)
  obtain ⟨L₁, h₁⟩ := Finite.exists_le fun k : Set.range π => (⟨N k.2.choose, hN _⟩ : T.set)
  obtain ⟨L', hL', a, b⟩ := T.directed hL L₁.2
  refine ⟨L', hL', a, fun L'' c _ i => ?_⟩
  let k : Set.range π := ⟨π i, i, rfl⟩
  rw [← hπ _ _ k.2.choose_spec, ← M.res_res (l k.2.choose) (le_trans (h₁ k) (b.trans c)), e, map_zero]

theorem ρ_congr {V : Type} [AddCommGroup V] [Module A V] {ρ : Representation A D.GK V} {L : D.Layer}
    (h : ∀ g ∈ L.sub, ∀ x, ρ g x = x) {g g' : D.GK} (e : L.toGal g = L.toGal g') : ρ g = ρ g' :=
  LinearMap.ext fun x => by simpa using (congrArg (ρ g) (h (g⁻¹ * g') (L.toGal_eq.1 e) x)).symm

theorem lim_h1 {M : Sys A D.GK (D.Adm T.n)} (fix : ∀ L : D.Adm T.n, ∀ g ∈ L.L.sub, ∀ x, M.ρ L g x = x)
    (hM : T.IsModule (M.limρ T.dir)) (hd : M.Descends (D.frame T.n lam)) (hB : T.Bot B) {h}
    (hh : h ∈ Z1p (M.limρ T.dir) B.U) : ∃ B', T.Ext (pPlaces p) B B' ∧ h ∈ B1 (M.limρ T.dir) B'.U := by
  classical
  obtain ⟨L₁, l₁, o₁, h0⟩ := hM.exists_over hB.over hh
  obtain ⟨L, hL, c, c1, c2, c3⟩ : ∃ L ∈ T.dir.set, ∃ c : D.GK → M.obj L, c 1 = 0 ∧
      (∀ g g', L.L.toGal g = L.L.toGal g' → c g = c g') ∧ ∀ g ∈ B.sub, M.of T.dir L (c g) = h g := by
    obtain ⟨L₂, hL₂, hs⟩ := M.exists_of_finset (Finset.univ.image fun γ => h (L₁.lift γ))
    choose f hf using fun γ => hs _ (Finset.mem_image_of_mem _ (Finset.mem_univ γ))
    have hf' (g : D.GK) (hg : g ∈ B.sub) : M.of T.dir L₂ (f (L₁.toGal g)) = h g := by
      have hu := L₁.toGal_eq.1 (L₁.toGal_lift (L₁.toGal g)).symm
      simpa [hf, h0 (g⁻¹ * L₁.lift (L₁.toGal g)) hu] using hh.1.2 g (g⁻¹ * L₁.lift (L₁.toGal g)) hg (l₁ hu)
    obtain ⟨L, hL, a, b⟩ := T.dir.directed hL₂ (Tower.Over.mem_dir (L := o₁.adm) o₁)
    refine ⟨L, hL, fun g => M.res a (f (L₁.toGal g) - f (L₁.toGal 1)), by simp, fun g g' e => ?_, fun g hg => ?_⟩
    · simp only [L₁.toGal_eq.2 (b (L.L.toGal_eq.1 e))]
    · rw [M.of_res hL₂ hL, map_sub, hf' g hg, hf' 1 (one_mem _), Z1.map_one hh.1, sub_zero]
  obtain ⟨L', hL', l, H⟩ := res_eq_zero M hL (fun g : B.sub × B.sub => (L.L.toGal g.1, L.L.toGal g.2))
    (fun g => c (g.1 * g.2) - (c g.1 + M.ρ L g.1 (c g.2)))
    (fun a b e => by
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      rw [c2 _ _ e1, c2 _ _ e2, c2 (a.1 * a.2) (b.1 * b.2) (by rw [map_mul, map_mul, e1, e2]), ρ_congr (fix L) e1])
    (fun g => by rw [map_sub, map_add, ← M.limρ_of hL, c3 _ g.1.2, c3 _ g.2.2, c3 _ (mul_mem g.1.2 g.2.2), hh.1.2 g.1 g.2 g.1.2 g.2.2, sub_self])
  obtain ⟨B', L'', e, o, l'⟩ := hB.exists_ge hL'
  obtain ⟨a, ha⟩ := hd.h1 (B := B') o.hasBottom (fun g => M.res (l.trans l') (c g))
    (fun g hg => by rw [c2 g 1 (by rw [map_one]; exact L.L.toGal_eq_one.2 (l (l' hg))), c1, map_zero])
    (fun g hg g' hg' => by simpa [sub_eq_zero, M.res_ρ] using H L'' l' (l.trans l') (⟨g, e.le hg⟩, ⟨g', e.le hg'⟩))
  exact ⟨B'.L, e, M.of T.dir L'' a, fun g hg => by
    rw [M.limρ_of o.mem_dir, ← map_sub, ← ha g hg, M.of_res hL o.mem_dir, c3 g (e.le hg)]⟩

theorem rl {M N E E' : Type} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] [AddCommGroup E] [Module A E]
    [AddCommGroup E'] [Module A E'] (d : M →ₗ[A] N) (f : E →ₗ[A] E') (x) :
    d.rTensor E' (f.lTensor M x) = f.lTensor N (d.rTensor E x) := by
  induction x <;> simp [*]

noncomputable def coeff {G ι E E' : Type} [Group G] [Preorder ι] [AddCommGroup E] [Module A E] [AddCommGroup E'] [Module A E']
    (M : Sys A G ι) (f : E →ₗ[A] E') : (M.tensor E).Hom (M.tensor E') :=
  ⟨fun _ => f.lTensor _, fun _ x => (rl _ f x).symm, fun _ x => (rl _ f x).symm⟩

theorem coeff_lim {G ι E E' : Type} [Group G] [Preorder ι] [AddCommGroup E] [Module A E] [AddCommGroup E'] [Module A E']
    {M N : Sys A G ι} (d : M.Hom N) (f : E →ₗ[A] E') (T : Dir ι) (v) :
    (d.tensor E').lim T ((coeff M f).lim T v) = (coeff N f).lim T ((d.tensor E).lim T v) :=
  Sys.lim_induction v fun L hL x => by
    rw [Sys.Hom.lim_of _ hL, Sys.Hom.lim_of _ hL, Sys.Hom.lim_of _ hL, Sys.Hom.lim_of _ hL]
    exact congrArg _ (rl _ f x)
end Bounds

namespace Cplx
open Bounds
variable {X : Cplx A D.GK (D.Adm T.n)}

variable (T) in
def BottomClassesVanish (X : Cplx A D.GK (D.Adm T.n)) : Prop :=
  ∀ B : D.Adm T.n, T.Bot B.L → ∀ z : X.d1.ker.obj B, X.C1.of T.dir B z.1 ∈ range (X.d0.lim T.dir)

theorem botDies_of_infl (H : ∀ B : D.Adm T.n, T.Bot B.L → ∀ z : X.d1.ker.obj B, ∃ (B' : D.Adm T.n) (l : B ≤ B') (h z' y : _),
    Cplx.Infl (F := D.frame T.n lam) X T.dir B' h z' ∧ X.d0.app B' y = (X.d1.ker.res l z - z').1) : X.BottomClassesVanish T := by
  intro B hB z
  obtain ⟨B', l, h, z', y, r, e⟩ := H B hB z
  refine (Submodule.sub_mem_iff_left _ r.inflated_mem_range_lim).1 ⟨X.C0.of T.dir B' y, ?_⟩
  rw [X.d0.lim_of r.bot.over.mem_dir, e, ← X.C1.of_res hB.over.mem_dir r.bot.over.mem_dir l, ← map_sub]; rfl

theorem ModP.acyclic (hX : X.ModP (D.frame T.n lam) p) (H : X.BottomClassesVanish T) : X.Acyclic T.dir := by
  set S := range (X.d0.lim T.dir)
  have hS (g : D.GK) : S ≤ S.comap (X.C1.limρ T.dir g) := by rintro _ ⟨v, rfl⟩; exact ⟨_, X.d0.lim_ρ g v⟩
  have m0 := X.C0.isModule_lim hX.fix0 (k := 1) (by simpa using hX.tors0)
  have m1 := X.C1.isModule_lim hX.fix1 (k := 1) (by simpa using hX.tors1)
  have inv {B : D.Layer} (hB : T.Bot B) (v : X.C1.lim T.dir) (hv : X.d1.lim T.dir v = 0) (hi : v ∈ Z0 (X.C1.limρ T.dir) B.U) : v ∈ S := by
    obtain ⟨L, hL, x, hx, rfl⟩ := X.d1.exists_of_lim_eq_zero hv
    obtain ⟨L', hL', l, h⟩ := res_eq_zero X.C1 hL (fun g : B.sub => L.L.toGal g) (fun g => X.C1.ρ L g x - x)
      (fun a b e => by rw [ρ_congr (hX.fix1 L) e]) fun g => by rw [map_sub, ← X.C1.limρ_of hL, hi g g.2, sub_self]
    obtain ⟨B', L'', e, o, l'⟩ := hB.exists_ge hL'
    obtain ⟨z, hz⟩ := X.d1.ker_inv (F := D.frame T.n lam) hX.desc1 hX.desc2 o.le' o.hasBottom (X.d1.ker.res (l.trans l') ⟨x, hx⟩)
      fun g hg => Subtype.ext (show X.C1.ρ L'' g (X.C1.res (l.trans l') x) = X.C1.res (l.trans l') x by
        simpa [sub_eq_zero, X.C1.res_ρ] using h L'' l' (l.trans l') ⟨g, e.le hg⟩)
    have hz : X.C1.res o.le' z.1 = X.C1.res (l.trans l') x := congrArg Subtype.val hz
    rw [← X.C1.of_res hL o.mem_dir (l.trans l'), ← hz, X.C1.of_res e.bot.over.mem_dir o.mem_dir]
    exact H B' e.bot z
  have dd (w : X.C0.lim T.dir) : X.d1.lim T.dir (X.d0.lim T.dir w) = 0 :=
    Sys.lim_induction w fun L hL x => by simp [Sys.Hom.lim_of, hL, X.dd]
  refine (X.acyclic_iff _).2 fun w => ⟨fun hw => by_contra fun hw0 => ?_, by rintro ⟨w, rfl⟩; exact dd w⟩
  obtain ⟨L₀, -, h₀⟩ := m1.fixed w
  obtain ⟨_, ⟨v, hv, rfl⟩, hv0, hfix⟩ := exists_fixed (ρ := (X.C1.limρ T.dir).quotient S hS) (L := L₀)
    (S.mkQ_surjective.forall.2 fun v => Sys.lim_induction v fun L _ x => by rw [← map_nsmul, ← map_nsmul, hX.tors1, map_zero, map_zero])
    ⊤ ((ker (X.d1.lim T.dir)).map S.mkQ)
    (by rintro g - _ ⟨v, hv : _ = _, rfl⟩; exact ⟨X.C1.limρ T.dir g v, by simp [X.d1.lim_ρ, hv], rfl⟩)
    (w := S.mkQ w) ⟨w, hw, rfl⟩ (fun h => hw0 ((Submodule.Quotient.mk_eq_zero S).1 h)) fun g hg => congrArg S.mkQ (h₀ g hg)
  obtain ⟨L, ⟨B, o⟩, hL⟩ := m1.fixed v
  obtain ⟨B', -, hB', k, hk, e⟩ := m0.lift (ρ' := X.C1.limρ T.dir) o.bot (X.d0.lim T.dir) X.d0.lim_ρ (h := fun g => X.C1.limρ T.dir g v - v)
    (o.mem_Z1p_of_cocycle (fun g hg => sub_eq_zero.2 (hL g hg)) (by simp)) fun g hg => (Submodule.Quotient.eq S).1 (hfix g (B.le_Kω hg))
  obtain ⟨B'', e', y, hy⟩ := lim_h1 hX.fix0 m0 hX.desc0 hB' hk
  refine hv0 ((Submodule.Quotient.mk_eq_zero S).2 ((S.sub_mem_iff_left ⟨y, rfl⟩).1 (inv e'.bot _ ?_ fun g hg => ?_)))
  · rw [map_sub, dd, sub_zero]; exact hv
  · rw [map_sub, sub_eq_sub_iff_sub_eq_sub, ← e g (e'.le hg), hy g hg, map_sub, X.d0.lim_ρ]

theorem Good.acyclic {𝔫 : Ideal A} (hX : X.Good (D.frame T.n lam) 𝔫) (hp : (p : A) ∈ 𝔫) (H : (X.tensor (A ⧸ 𝔫)).BottomClassesVanish T) {k : ℕ}
    (E : Type) [AddCommGroup E] [Module A E] (hE : ∀ a ∈ 𝔫 ^ k, ∀ x : E, a • x = 0) : (X.tensor E).Acyclic T.dir := by
  have one (E : Type) [AddCommGroup E] [Module A E] (hE : Module.IsTorsionBySet A E 𝔫) : (X.tensor E).Acyclic T.dir := by
    refine ModP.acyclic (lam := lam) (hX.tensor_modP_of_isTorsionBySet hp hE) fun B hB z => ?_
    refine (hX.span (B := B) hB.bottom.hasBottom E hE).trans
      (c := (range ((X.d0.tensor E).lim T.dir)).comap ((X.C1.tensor E).of T.dir B)) (iSup_le fun φ => ?_) z.2
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨v, hv⟩ := H B hB ⟨x, hx⟩
    exact ⟨_, (coeff_lim X.d0 φ _ v).trans ((congrArg _ hv).trans ((coeff X.C1 φ).lim_of hB.over.mem_dir x))⟩
  induction k generalizing E with
  | zero => exact one E fun x a => hE a (by simp) x
  | succ k ih =>
    let N := Submodule.torsionBySet A E 𝔫
    have a1 := (acyclic_iff _ _).1 (one N (Submodule.torsionBySet_isTorsionBySet _))
    have a2 := (acyclic_iff _ _).1 (ih (E ⧸ N) fun a ha => N.mkQ_surjective.forall.2 fun x =>
      (Submodule.Quotient.mk_eq_zero N).2 ((Submodule.mem_torsionBySet_iff _ _).2 fun b => by
        rw [smul_smul, mul_comm]; exact hE _ (Ideal.mul_mem_mul ha b.2) x))
    have dd (w : (X.C0.tensor E).lim T.dir) : (X.d1.tensor E).lim T.dir ((X.d0.tensor E).lim T.dir w) = 0 :=
      Sys.lim_induction w fun L hL x => by
        rw [Sys.Hom.lim_of _ hL, Sys.Hom.lim_of _ hL]; exact (congrArg _ ((X.tensor E).dd x)).trans (map_zero _)
    refine (acyclic_iff _ _).2 fun w => ⟨fun (hw : (X.d1.tensor E).lim T.dir w = 0) => ?_, by rintro ⟨w, rfl⟩; exact dd w⟩
    obtain ⟨y, hy⟩ := (a2 _).1 ((coeff_lim X.d1 N.mkQ _ w).trans (by rw [hw, map_zero]))
    obtain ⟨y, rfl⟩ := (coeff X.C0 N.mkQ).lim_surjective (fun L => lTensor_surjective _ N.mkQ_surjective) y
    obtain ⟨u, hu⟩ := ((coeff X.C1 N.subtype).lim_exact (coeff X.C1 N.mkQ)
      (fun L => lTensor_exact _ (exact_subtype_mkQ N) N.mkQ_surjective) (w - (X.d0.tensor E).lim T.dir y)).1
      (by rw [map_sub, ← coeff_lim, ← hy]; exact sub_self _)
    obtain ⟨t, rfl⟩ := (a1 u).1 ((coeff X.C2 N.subtype).lim_injective
      (fun L => have := hX.g2.flat L; Module.Flat.lTensor_preserves_injective_linearMap _ N.injective_subtype)
      ((coeff_lim X.d1 N.subtype _ u).symm.trans (by rw [hu, map_sub, dd, hw, sub_zero, map_zero])))
    exact ⟨(coeff X.C0 N.subtype).lim T.dir t + y, (map_add _ _ _).trans (eq_sub_iff_add_eq.1 ((coeff_lim X.d0 _ _ t).trans hu))⟩

end Cplx
end ArtinSoluble.R
