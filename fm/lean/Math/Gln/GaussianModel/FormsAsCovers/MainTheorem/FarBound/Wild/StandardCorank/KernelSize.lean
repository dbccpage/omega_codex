import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.Defs

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Far.Standard

open CategoryTheory Limits Real RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Hall.Angles.Regular FormsAsCovers.GenericFibreTheory.Rational Lift Lift.Same Transport Transport.Frame
open FormsAsCovers.Hall.Angles.Ordinary
open FormsAsCovers.Language (middle)
open scoped ZeroObject

variable {G B S J : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r s t : ℕ} {𝔸 : Axes 𝒜 r} {T : Set G}

local notation "𝐌" => Mat_ (GenericFibreTheory.Rational.Deg 𝒜)

def Narrow (V : Ordinary 𝒜) (s : ℕ) : Prop := ∀ x ∈ V, Fintype.card x.left.ι ≤ s ∧ Fintype.card x.right.ι ≤ s

variable (𝔸 J) in
structure Rays where
  deg : J → ℚ →+ G
  sections (j) : ∀ a > 0, ∃ x : Fin (r + 1) → Subring.center B, (∀ i, (x i).1 ∈ 𝒜 (deg j a)) ∧ ∀ ⦃𝔹 : Axes 𝒜 r⦄, Transport.Same 𝔸 𝔹 → 𝔹.NoZero (.range fun i => (x i).1)

local instance : HasBinaryBiproducts 𝐌 := hasBinaryBiproducts_of_finite_biproducts _

def Sized (T : Set G) (s : ℕ) (X : 𝐌) : Prop := ∃ (Y : 𝐌) (_ : X ≅ Y), (∀ i, (Y.X i).g ∈ T) ∧ Fintype.card Y.ι = s

theorem Sized.sum {X Y : 𝐌} : Sized T s X → Sized T t Y → Sized T (s + t) (X ⊞ Y) := by
  rintro ⟨U, i, a, rfl⟩ ⟨V, j, b, rfl⟩
  let W : 𝐌 := ⟨U.ι ⊕ V.ι, Sum.elim U.X V.X⟩
  let E k := (Mat_.embedding _).obj (W.X k)
  refine ⟨W, biprod.mapIso (i ≪≫ U.isoBiproductEmbedding) (j ≪≫ V.isoBiproductEmbedding) ≪≫ (?_ : (⨁ fun k => E (.inl k)) ⊞ (⨁ fun k => E (.inr k)) ≅ ⨁ E) ≪≫
    W.isoBiproductEmbedding.symm, Sum.rec a b, Fintype.card_sum⟩
  clear_value E
  exact ⟨biproduct.lift (Sum.rec (biprod.fst ≫ biproduct.π _ ·) (biprod.snd ≫ biproduct.π _ ·)), biprod.lift (biproduct.lift fun _ => biproduct.π ..) (biproduct.lift fun _ => biproduct.π ..),
    biprod.hom_ext _ _ (biproduct.hom_ext _ _ (by simp)) (biproduct.hom_ext _ _ (by simp)), biproduct.hom_ext _ _ (by rintro (_ | _) <;> simp)⟩

namespace Rays
variable (d : Rays J 𝔸)

theorem exists_scalars (a δ : ℚ) : ∃ k, ∀ j, ∃ x : Fin k → Subring.center B, (∀ i, (x i).1 ∈ 𝒜 (d.deg j a)) ∧ (0 < a → 0 < δ → ∀ ⦃𝔹 : Axes 𝒜 r⦄, Transport.Same 𝔸 𝔹 →
    ∀ (R : Type) [Ring R] [BigLength R] ⦃X Q⦄ (q : (𝔹.twist R (d.deg j a)).obj X ⟶ Q), (∀ i, X.times (x i) _ ≫ q = 0) →
      (∀ b ∈ Set.Icc (-δ) a, ∀ n ≥ (1 : ℤ), Perp (((𝔹.twist R (d.deg j b)).obj X)⟦n⟧) Q) → q = 0) := by
  by_cases h : 0 < a ∧ 0 < δ; swap; exact ⟨0, fun _ => ⟨0, by simp, fun a b => (h ⟨a, b⟩).elim⟩⟩
  obtain ⟨p, pos⟩ := h; revert a
  refine small_induction (ε := (δ / (r + 1) : ℚ)) (by positivity) (fun a p l => ⟨r + 1, fun j => ?_⟩) fun a p ⟨k, h⟩ => ⟨k * k, fun n => ?_⟩
  · obtain ⟨x, mem, no⟩ := d.sections j a p
    replace l := (le_div_iff₀ (by positivity)).1 (Rat.cast_le.1 l)
    refine ⟨x, mem, fun _ _ _ s R _ _ X Q q z far => eq_zero_of_sections (d.deg j) mem (no s) q z fun i lt => ?_⟩
    have : (i : ℚ) ≤ r + 1 := mod_cast lt.le
    exact far _ ⟨by nlinarith, (neg_nonpos.2 (by positivity)).trans p.le⟩
  obtain ⟨x, mem, h⟩ := h n
  have two : d.deg n a + d.deg n a = d.deg n (2 * a) := by rw [two_mul, map_add]
  refine ⟨fun i => x (finProdFinEquiv.symm i).1 * x (finProdFinEquiv.symm i).2, fun _ => two ▸ SetLike.mul_mem_graded (mem _) (mem _), fun _ _ 𝔹 s R _ _ X Q q z far =>
    zero_of_epi_comp ((𝔹.twistAdd R _ _ _ two).hom.app X) (h p pos s R (X := (𝔹.twist R (d.deg n a)).obj X) _
      (fun j => h p pos s R _ (fun i => ?_) fun b m => far b ⟨m.1, by linarith [m.2]⟩) fun b ⟨_, _⟩ j l =>
        (far (a + b) ⟨by linarith, by linarith⟩ j l).of_iso (Functor.mapIso _ ((𝔹.twistAdd R _ _ _ (map_add ..).symm).app X).symm) (.refl _))⟩
  specialize z (finProdFinEquiv (i, j))
  simp only [Equiv.symm_apply_apply] at z
  rwa [reassoc_of% 𝔹.toTwist_twist R (x j) X two, ← Category.assoc, Large.times, 𝔹.toTwist_comp (R := R) (h := mem i)]

def kernelSizeData : Stock :=
  letI : Preadditive (J → 𝐌) := ⟨fun X Y => @Pi.addCommGroup J _ fun j => Preadditive.homGroup (X j) (Y j), fun _ _ _ a b c => funext fun j => Preadditive.add_comp _ _ _ (a j) (b j) (c j),
    fun _ _ _ a b c => funext fun j => Preadditive.comp_add _ _ _ (a j) (b j) (c j)⟩
  { 𝒞 := J → 𝐌
    hasZero := ⟨fun _ => 0, (IsZero.iff_id_eq_zero _).2 (funext fun _ => id_zero (C := 𝐌))⟩
    sums := ⟨fun X Y => hasBinaryBiproduct_of_total ⟨fun j => X j ⊞ Y j, fun _ => biprod.fst, fun _ => biprod.snd, fun _ => biprod.inl, fun _ => biprod.inr,
      funext fun j => biprod.inl_fst (X := X j) (Y := Y j), funext fun j => biprod.inl_snd (X := X j) (Y := Y j), funext fun j => biprod.inr_fst (X := X j) (Y := Y j),
      funext fun j => biprod.inr_snd (X := X j) (Y := Y j)⟩ (funext fun j => biprod.total (X := X j) (Y := Y j))⟩
    O a j := (Mat_.embedding _).obj ⟨d.deg j (1 * a)⟩
    k a δ := (d.exists_scalars (1 * a) δ).choose
    sec a δ i j := (Mat_.embedding (GenericFibreTheory.Rational.Deg 𝒜)).map ⟨((d.exists_scalars (1 * a) δ).choose_spec j).choose i,
      show _ ∈ 𝒜 (d.deg j (1 * a) - d.deg j (1 * 0)) by rw [mul_zero, map_zero, sub_zero]; exact ((d.exists_scalars (1 * a) δ).choose_spec j).choose_spec.1 i⟩ }

def action {𝔹 : Axes 𝒜 r} (same : Transport.Same 𝔸 𝔹) (j one secs) (R : Type) [Ring R] [BigLength R] :
    Hall.Angles.Ordinary.Action d.kernelSizeData ((Divisible.mk (𝔸 := 𝔹) (d.deg j) one secs).setting R one_pos) where
  Φ := Pi.eval (fun _ : J => 𝐌) j ⋙ onMod 𝔹 R
  additive := ⟨fun {_ _ f g} => (onMod 𝔹 R).map_add (f := f j) (g := g j)⟩
  iso a := onModIso 𝔹 R ⟨_⟩
  zero A _ := onMod_zero (A j)
  nine x _ _ _ := onMod_nine (x j)
  span a p δ pos X Q q z far := ObjectProperty.hom_ext _ <| ((d.exists_scalars (1 * a) δ).choose_spec j).choose_spec.2 (by simpa) pos same R q.hom
    (fun i => by
      have e := (Category.assoc ..).symm.trans (((onModIso_comm _ X).symm =≫ q.hom).trans ((Category.assoc ..).trans (congrArg (·.hom) (z i))))
      replace e := zero_of_epi_comp ((isFin _).ι.map ((onModIso 𝔹 R _).hom.app X)) e
      have k := 𝔹.toTwist_comp (R := R) (E := X.obj) (x := 1) (a := d.deg j (1 * 0)) (b := d.deg j (1 * a))
        (y := ((d.exists_scalars (1 * a) δ).choose_spec j).choose i) (by simpa using SetLike.one_mem_graded 𝒜)
      rw [one_mul (M := Subring.center B)] at k
      exact (k.symm =≫ _).trans ((Category.assoc ..).trans ((_ ≫= e).trans comp_zero)))
    fun b m j l => one_mul b ▸ (FinPart.perp_iff.1 (far b (by simpa using m) j l)).of_iso (FinPart.shiftIso ..) (.refl _)

theorem sized_pow {X : d.kernelSizeData.𝒞} {j} (h : Sized T s (X j)) : ∀ n, Sized T (s * n) (pow X n j)
  | 0 => ⟨⟨Empty, nofun⟩, ((IsZero.iff_id_eq_zero _).2 (congrFun (id_zero (C := d.kernelSizeData.𝒞)) j)).iso ((IsZero.iff_id_eq_zero _).2 (funext nofun)), nofun, rfl⟩
  | n + 1 =>
    let F : d.kernelSizeData.𝒞 ⥤ 𝐌 := Pi.eval (fun _ : J => 𝐌) j
    have : F.Additive := ⟨rfl⟩; have := preservesBinaryBiproducts_of_preservesBiproducts F
    let ⟨Y, i, k⟩ := (sized_pow h n).sum h; ⟨Y, F.mapBiprod _ _ ≪≫ i, k⟩

open RamanujanBound.Descent in
theorem exists_brief {ξ : ℚ} {N} (V : Short.Brief d.kernelSizeData ξ N) : ∃ s, ∀ j, ∃ W : Ordinary 𝒜, W.length = N ∧ W.IsIn (d.deg j '' Set.Icc 0 ξ) ∧ Narrow W s ∧
    ∀ ⦃𝔹⦄ same one secs (R : Type) [Ring R] [BigLength R] (X Y : Axes.Mod 𝔹 R), (X ≅ Y) → Nonempty ((d.action (𝔹 := 𝔹) same j one secs R).apply V X ≅ W.apply Y) := by
  have among j {a} (p : a ∈ Set.Icc 0 ξ) : Sized (d.deg j '' Set.Icc 0 ξ) 1 (d.kernelSizeData.O a j) := ⟨_, .refl _, fun _ => ⟨1 * a, by rwa [one_mul], rfl⟩, rfl⟩
  obtain ⟨V, rfl, h⟩ := V
  induction V with
  | nil => exact ⟨0, fun _ => ⟨[], rfl, nofun, nofun, fun _ _ _ _ _ _ _ _ _ e => ⟨e⟩⟩⟩
  | cons x V ih =>
    obtain ⟨⟨η, p, lt, n, a, b, left, right⟩, k⟩ := List.forall_mem_cons.1 h
    replace lt := (Rat.cast_lt.1 lt).le
    obtain ⟨s, ih⟩ := ih k
    refine ⟨s + (1 * n * a + 1 * n * b), fun l => ?_⟩
    obtain ⟨W, len, m, narrow, ih⟩ := ih l
    obtain ⟨_, i, u, c⟩ : Sized (d.deg l '' Set.Icc 0 ξ) (1 * n * a) (x.left l) := left ▸ d.sized_pow (d.sized_pow (among l ⟨le_rfl, p.le.trans lt⟩) n) a
    obtain ⟨_, j, v, c'⟩ : Sized (d.deg l '' Set.Icc 0 ξ) (1 * n * b) (x.right l) := right ▸ d.sized_pow (d.sized_pow (among l ⟨p.le, lt⟩) n) b
    refine ⟨.mk (i.inv ≫ x.hom l ≫ j.hom) :: W, congrArg (· + 1) len, List.forall_mem_cons.2 ⟨⟨u, v⟩, m⟩,
      List.forall_mem_cons.2 ⟨⟨c.trans_le (by omega), c'.trans_le (by omega)⟩, fun x m => (narrow x m).imp le_add_right le_add_right⟩, fun 𝔹 same one secs R _ _ X Y e => ih same one secs R _ _ ?_⟩
    exact (coneCongr (f := ((onMod 𝔹 R).map (x.hom l)).app X) (f' := ((onMod 𝔹 R).map (i.inv ≫ x.hom l ≫ j.hom)).app Y)
      (Functor.mapIso _ e ≪≫ ((onMod 𝔹 R).mapIso i).app Y) (Functor.mapIso _ e ≪≫ ((onMod 𝔹 R).mapIso j).app Y)
      (by simpa [-NatTrans.naturality, -NatTrans.naturality_assoc] using (((onMod 𝔹 R).map (x.hom l)).naturality_assoc e.hom (((onMod 𝔹 R).map j.hom).app Y)).symm)).symm

end Rays

theorem rooted_of_based {s : Setting r} {H ν} {ρ : Stability s.D} : Based H ν ρ → Rooted (Same.margin r) (width r) H ρ := by
  rintro ⟨good, z, near, adm, K, K0, W, W0, σ, g, sees, -, ξ, pos, turns⟩
  refine ⟨good.Z, z, near, adm, K, K0, W, W0, σ, g, sees, fun ζ p => ?_⟩
  have refl (σ : Stability s.D) : Same.Pulls (𝟭 s.D) σ σ := ⟨.rfl, .rfl, fun _ => rfl⟩
  obtain ⟨τ, -, w, c, -⟩ := (refl σ).exists_chain ⟨fun _ => rfl, fun _ => ⟨_, refl _⟩, fun _ _ _ _ => ⟨.rfl, .rfl⟩⟩ g K0 adm (lt_min pos p) (4 * (r + 1))
  exact ⟨τ, w, c.mono (by simp), turns _ _ (c.mono (by simp))⟩

set_option maxHeartbeats 800000 in
theorem exists_kernel [Module ℝ G] [NeZero r] (A : Language.Rich 𝔸) {θ ε ξ : ℝ} (l : |θ| < π / 2) (pos : 0 < ε) (ξ0 : 0 < ξ) : ∃ s w, ∀ h, IsAmple A h →
    ∃ V : Ordinary 𝒜, Narrow V s ∧ V.length ≤ 4 * (r + 1) ∧ V.IsIn {g | Dom A (ξ • h) g} ∧ ∀ (c : Coeffs) (X : 𝔸.Mod c.R), letI σ := (numbers r).σ ⟨A, c⟩ h
      |w * ((V.apply X).obj.hl 0 (middle r)).toReal - σ.rk θ X| ≤ ε * σ.mass X := by
  obtain zero | ⟨⟨ρ, comes⟩, _, _, τ, main, computes⟩ := or_and_left.2 ⟨(numbers r).comes, exists_based r⟩
  · refine ⟨0, 0, fun h _ => ⟨[], nofun, by simp, nofun, fun c X => ?_⟩⟩
    simpa [Stability.rk_of_above _ (.zero (zero ⟨A, c⟩ X)) le_rfl] using mul_nonneg pos.le (Stability.mass_nonneg ..)
  obtain ⟨q, q0, lt⟩ := exists_pos_rat_lt ξ0
  let d : Rays {h // ∃ (𝔹 : Axes 𝒜 r) (_ : Language.Rich 𝔹), Transport.Same 𝔸 𝔹 ∧ 𝔹.h = (ρ : ℝ)⁻¹ • h} 𝔸 := ⟨fun h => .mk' (fun a => (a : ℝ) • (ρ : ℝ)⁻¹ • h.1) (by simp [add_smul]), fun h a p =>
    let ⟨_, A', k, e⟩ := h.2; (A'.divisible.sections a p).imp fun _ => .imp (by rw [Language.Rich.deg_eq, e]; exact id)
      fun no 𝔹 s j => pow_mem_of_noZero (𝔹.central j) (pow_mem_of_noZero (𝔹.central j) (s.2 j) k.1) no⟩
  obtain ⟨V, N, p, c⟩ := computes θ l ε pos q (mod_cast q0) d.kernelSizeData
  obtain ⟨s, brief⟩ := d.exists_brief V
  refine ⟨s, N⁻¹, fun h ample => ?_⟩
  by_cases fine : ∃ (𝔹 : Axes 𝒜 r) (_ : Language.Rich 𝔹), Transport.Same 𝔸 𝔹 ∧ 𝔹.h = (ρ : ℝ)⁻¹ • h; swap
  · exact ⟨[], nofun, by simp, nofun, fun c => let ⟨_, x, y, z, _⟩ := comes ⟨A, c⟩ h ample; (fine ⟨_, x, y, z⟩).elim⟩
  obtain ⟨W, length, degrees, narrow, iso⟩ := brief ⟨h, fine⟩
  have sub : d.deg ⟨h, fine⟩ '' Set.Icc 0 q ⊆ {g | Dom A (ξ • h) g} := Set.image_subset_iff.2 fun a ⟨z, l⟩ => show Dom A (ξ • h) ((a : ℝ) • (ρ : ℝ)⁻¹ • h) by
    rw [smul_smul]; exact .of_abs ample.nef (by grw [abs_of_nonneg (by positivity), ρ.cast_inv_le_one, l, lt, mul_one])
  refine ⟨W, narrow, length.le, fun x m => ⟨fun i => sub ((degrees x m).1 i), fun i => sub ((degrees x m).2 i)⟩, ?_⟩
  rintro ⟨R⟩ (X : 𝔸.Mod R)
  obtain ⟨(𝔹 : Axes 𝒜 r), (A' : Language.Rich 𝔹), (same : Transport.Same 𝔸 𝔹), (e : 𝔹.h = (ρ : ℝ)⁻¹ • h), -, (σ : Stability (𝔹.Mod R)), based, eq⟩ := comes ⟨A, ⟨R⟩⟩ h ample
  obtain ⟨α, iso⟩ : ∃ α : Hall.Angles.Ordinary.Action d.kernelSizeData (A'.divisible.setting R one_pos), ∀ X : 𝔹.Mod R, Nonempty (α.apply V X ≅ W.apply X) := by
    have : A'.divisible.deg = d.deg ⟨h, fine⟩ := AddMonoidHom.ext fun _ => by rw [Language.Rich.deg_eq, e]; rfl
    revert this; generalize A'.divisible = k
    obtain ⟨deg, one, secs⟩ := k
    rintro (rfl : deg = _)
    exact ⟨_, fun X => iso same one secs R X X (.refl _)⟩
  replace c : Computes (s := A'.divisible.setting R one_pos) σ θ ε fun X => h₀ (α.apply V X) / N :=
    Rooted.eq α (hasKoszul _ _) (isLength_h₀ _) (rooted_of_based (main ⟨A', ⟨R⟩⟩).1) (rooted_of_based based) ▸ c ⟨A', ⟨R⟩⟩ α
  rw [show (numbers r).σ ⟨A, ⟨R⟩⟩ h = (σ.rotate (2 * (r + 1) * π)).comap (switch (𝔸 := 𝔸) 𝔹) from eq]
  simp only [Stability.mass_comap, Stability.mass_rotate, rk_comap, Language.rk_rotate, ← homologyLength_apply_switch (𝔸' := 𝔹) W X]
  generalize (switch 𝔹).obj X = X
  refine le_of_eq_of_le ?_ (c X {(middle r : ℤ)})
  have e (n : ℤ) : h₀ (α.apply V (X⟦n⟧)) = h₀ ((W.apply X)⟦n⟧) := congrArg ENNReal.toReal (Large.cohomologyLength_congr₂ ((isFin _).ι.mapIso
    ((α.shift V X n).some ≪≫ (shiftFunctor _ n).mapIso (iso X).some)) 0 0)
  rw [Finset.sum_singleton, ← h₀_shift, ← e, ← div_eq_inv_mul, show θ - 2 * (r + 1) * π = θ + (middle r : ℤ) * π by simp only [middle]; push_cast; ring]

end FormsAsCovers.Summit.Far.Standard
