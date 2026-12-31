import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Patching
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh.Kunneth₂
open CategoryTheory MonoidalCategory Filter
open ArtinAllFields.OperatorCalculus (Htpy RankAt)
variable {A : Type} [CommRing A] {M N L : ModuleCat.{0} A} {r : ℕ} {Y Y' Z : ArtinAllFields.OperatorCalculus.Cx A} {f g : Y ⟶ Y'} {u : A} {j t J : ℤ} {ρ : ℤ → ℕ}
open CochainComplex

def Fac (r : ℕ) (f : M ⟶ N) : Prop := ∃ (s : Fin r → M →ₗ[A] A) (t : Fin r → N), ∀ v, f.hom v = ∑ l, s l v • t l

theorem fac_iff {f : M ⟶ N} : Fac r f ↔ ∃ (s : M ⟶ .of A (Fin r → A)) (t : _ ⟶ N), f = s ≫ t := by
  refine ⟨fun ⟨s, t, e⟩ => ⟨ModuleCat.ofHom (.pi s), ModuleCat.ofHom (Fintype.linearCombination A t), ModuleCat.hom_ext (LinearMap.ext e)⟩, ?_⟩
  rintro ⟨s, t, rfl⟩
  exact ⟨fun l => .proj l ∘ₗ s.hom, _, fun v => t.hom.pi_apply_eq_sum_univ (s.hom v)⟩

theorem fac_zero {f : M ⟶ N} : Fac 0 f ↔ f = 0 := by simp [Fac, ModuleCat.hom_ext_iff, LinearMap.ext_iff]
theorem Fac.pre {f : M ⟶ N} (h : Fac r f) (g : L ⟶ M) : Fac r (g ≫ f) := have ⟨s, t, e⟩ := h; ⟨(s · ∘ₗ g.hom), t, fun _ => e _⟩
theorem Fac.post {f : M ⟶ N} (h : Fac r f) (g : N ⟶ L) : Fac r (f ≫ g) := have ⟨s, t, e⟩ := h; ⟨s, g.hom ∘ t, by simp [e]⟩
theorem Fac.of_sum {ι : Type} [Fintype ι] {f : M ⟶ N} (s : ι → M →ₗ[A] A) (t : ι → N) (e : f.hom = ∑ l, (s l).smulRight (t l)) : Fac (Fintype.card ι) f :=
  ⟨s ∘ (Fintype.equivFin ι).symm, t ∘ (Fintype.equivFin ι).symm, by rw [e, ← (Fintype.equivFin ι).symm.sum_comp]; simp⟩

def Above (t : ℤ) (Y : ArtinAllFields.OperatorCalculus.Cx A) : Prop := ∀ j > t, ∀ v : Y.X j, v = 0

@[elab_as_elim] theorem down (t : ℤ) {P : ℤ → Prop} (top : ∀ j > t, P j) (step : ∀ j, P (j + 1) → P j) (j) : P j :=
  Int.inductionOn' j (t + 1) (top _ (by omega)) (fun _ _ _ => top _ (by omega)) fun _ _ h => step _ (by simpa)

theorem d_map (f : Y ⟶ Y') (j k v) : (Y'.d j k).hom ((f.f j).hom v) = (f.f k).hom ((Y.d j k).hom v) := congr($(f.comm j k).hom v)

abbrev ho := HomotopyCategory.quotient (ModuleCat.{0} A) (.up ℤ)
theorem ho_eq : Htpy f g ↔ ho.map f = ho.map g := ⟨fun h => HomotopyCategory.eq_of_homotopy _ _ h.some, fun h => ⟨HomotopyCategory.homotopyOfEq _ _ h⟩⟩

theorem exists_htpy (f : Y ⟶ Y') (h : ∀ i j, Y.X i ⟶ Y'.X j) : ∃ g, Htpy f g ∧ ∀ j, g.f j = f.f j - h j (j - 1) ≫ Y'.d _ j - Y.d j (j + 1) ≫ h _ j := by
  refine ⟨f - Homotopy.nullHomotopicMap' fun i j _ => h i j, by simp [ho_eq, ho_eq.1 ⟨Homotopy.nullHomotopy' _⟩], fun j => ?_⟩
  rw [HomologicalComplex.sub_f_apply, Homotopy.nullHomotopicMap'_f (k₂ := j - 1) (k₀ := j + 1) (by simp) (by simp)]; abel

theorem rankAt_id_iff_exists_fac : RankAt (.id A) f j r ↔ ∃ a b, Fac r (f.f j - a ≫ Y'.d (j - 1) j - Y.d j (j + 1) ≫ b) := by
  simp only [RankAt, show RingHom.ker (RingHom.id A) = ⊥ from rfl, Submodule.bot_smul, Submodule.mem_bot, sub_eq_zero, fac_iff]
  refine ⟨fun ⟨h, u, a, b, s, t, e⟩ => ?_, fun h => ⟨1, isUnit_one, by rwa [one_smul]⟩⟩
  obtain ⟨c, k : c * h = 1⟩ := u.exists_left_inv
  exact ⟨c • a, c • b, c • s, t, by simp [← e, smul_sub, smul_smul, k]⟩

theorem rank_iff : RankAt (.id A) f j r ↔ ∃ g, Htpy f g ∧ Fac r (g.f j) := by
  refine rankAt_id_iff_exists_fac.trans ⟨fun ⟨a, b, h⟩ => ?_, fun ⟨g, h, k⟩ => ?_⟩
  · exact (exists_htpy f (Function.update (Pi.single (j + 1) (Pi.single j b)) j (Pi.single (j - 1) a))).imp fun g e => ⟨e.1, by simpa [e.2] using h⟩
  · obtain ⟨h, e⟩ := Tot.htpy_iff.1 h
    exact ⟨h _ _, h _ _, by convert k using 1; rw [e (j - 1) j _ (by simp) rfl]; abel⟩

theorem rank_proj [Module.Projective A (Y.X j)] (y : Fin r → Y'.X j)
    (h : ∀ v, ∃ (w : _) (c : Fin r → A), (Y'.d (j - 1) j).hom w + ∑ l, c l • y l = (f.f j).hom v) : RankAt (.id A) f j r := by
  let F := (Y'.d (j - 1) j).hom.coprod (Fintype.linearCombination A y)
  obtain ⟨g, e⟩ := Module.projective_lifting_property F.rangeRestrict ((f.f j).hom.codRestrict F.range fun v => have ⟨w, c, e⟩ := h v; ⟨(w, c), e⟩)
    F.surjective_rangeRestrict
  refine rankAt_id_iff_exists_fac.2 ⟨ModuleCat.ofHom (.fst _ _ _ ∘ₗ g), 0, fun l => .proj l ∘ₗ .snd _ _ _ ∘ₗ g, y, fun v => ?_⟩
  have : F (g v) = (f.f j).hom v := congr(($e v).1)
  simp [← this, F, Fintype.linearCombination_apply]

def low (u : A) (J : ℤ) : Submodule A (Y ⟶ Y') where
  carrier := {f | ∃ (k : ℕ) (g : _), Htpy (u ^ k • f) g ∧ ∀ j ≥ J, g.f j = 0}
  zero_mem' := ⟨0, 0, by simp [ho_eq]⟩
  add_mem' := fun ⟨k, g, e, z⟩ ⟨l, g', e', z'⟩ => ⟨k + l, u ^ l • g + u ^ k • g', by simp [ho_eq, ← ho_eq.1 e, ← ho_eq.1 e']; module, fun j h => by simp [z j h, z' j h]⟩
  smul_mem' := fun a _ ⟨k, g, e, z⟩ => ⟨k, a • g, by simp [ho_eq, ← ho_eq.1 e]; module, fun j h => by simp [z j h]⟩

theorem low_pre (h : f ∈ low u J) (a : Z ⟶ Y) : a ≫ f ∈ low u J := have ⟨k, g, e, z⟩ := h; ⟨k, a ≫ g, by simp [ho_eq, ← ho_eq.1 e], fun j h => by simp [z j h]⟩
theorem low_post (h : f ∈ low u J) (a : Y' ⟶ Z) : f ≫ a ∈ low u J := have ⟨k, g, e, z⟩ := h; ⟨k, g ≫ a, by simp [ho_eq, ← ho_eq.1 e], fun j h => by simp [z j h]⟩
theorem low_congr (h : f ∈ low u J) (a : ho.map g = ho.map f) : g ∈ low u J := have ⟨k, g, e, z⟩ := h; ⟨k, g, by simp [ho_eq, ← ho_eq.1 e, a], z⟩
theorem low_shift (h : f ∈ low u (J + t)) : f⟦t⟧' ∈ low u J := have ⟨k, g, e, z⟩ := h; ⟨k, g⟦t⟧', ⟨e.some.shift t⟩, fun j h => z (j + t) (by omega)⟩

theorem low_null {C : Type} [CommRing C] {g : A →+* C} (hu : IsUnit (g u)) (h : ∀ J, f ∈ low u J) : ArtinAllFields.OperatorCalculus.Null g f := fun j =>
  have ⟨k, _, e, z⟩ := h j
  ((rank_iff.2 ⟨_, e, fac_zero.2 (z j le_rfl)⟩).of_ker (y := g) (by simp) fun _ h => h.map g).of_smul (by rw [map_pow]; exact hu.pow k)

theorem low_all (B : Betti u Y ρ) (z : ∀ j ≤ t, ρ j = 0) (h : f ∈ low u t) (J) : f ∈ low u J := by
  have top (J) (l : J > t) : f ∈ low u J := have ⟨k, g, e, z⟩ := h; ⟨k, g, e, fun j _ => z j (by omega)⟩
  refine down t top (fun j ⟨k, g, e, zg⟩ => (lt_or_ge t j).elim (top j) fun le => ?_) J
  obtain ⟨l, r⟩ := B j
  obtain ⟨φ, e', r⟩ := rank_iff.1 r
  rw [z j le, fac_zero] at r
  refine ⟨k + l, φ ≫ g, by simp [ho_eq, ← ho_eq.1 e, ← ho_eq.1 e']; module, fun n le => ?_⟩
  obtain rfl | lt := le.eq_or_lt
  exacts [by simp [r], by simp [zg n lt]]

theorem betti_shift (B : Betti u Y ρ) (t : ℤ) : Betti u (Y⟦t⟧) fun j => ρ (j + t) := fun j => (B (j + t)).imp fun _ r =>
  have ⟨g, e, r⟩ := rank_iff.1 r; rank_iff.2 ⟨g⟦t⟧', ⟨e.some.shift t⟩, r⟩

theorem exists_contract (B : Betti u Y ρ) (hu : IsUnit u) : ∃ χ, Htpy (𝟙 Y) χ ∧ ∀ j, (∀ i ≤ j + 1, ρ i = 0) → χ.f j = 0 := by
  choose g h r using fun j => rank_iff.1 (B.rankAt hu j)
  choose h e using fun j => Tot.htpy_iff.1 (h j)
  refine (exists_htpy (𝟙 Y) fun j i => h j j i ≫ Y.d i j ≫ h i j i).imp fun χ k => ⟨k.1, fun j z => ?_⟩
  replace z (i) (l : i ≤ j + 1) : (g i).f i = 0 := fac_zero.1 (z i l ▸ r i)
  have a : Y.d (j - 1) j = Y.d (j - 1) j ≫ h (j - 1) j (j - 1) ≫ Y.d (j - 1) j := by
    simpa [z (j - 1) (by omega)] using e (j - 1) (j - 1 - 1) (j - 1) j (by simp) (by simp) =≫ Y.d (j - 1) j
  have b : Y.d j (j + 1) = Y.d j (j + 1) ≫ h (j + 1) (j + 1) j ≫ Y.d j (j + 1) := by simpa [z] using Y.d j (j + 1) ≫= e (j + 1) j _ _ rfl rfl
  rw [k.2, e j (j - 1) j _ (by simp) rfl, Category.assoc, Category.assoc, ← a, ← reassoc_of% b]; simp [z]

theorem low_zero (B : Betti u Y ρ) (z : ∀ j ≤ t, ρ j = 0) (h : f ∈ low u t) {C : Type} [CommRing C] {g : A →+* C} (𝒞 : ArtinAllFields.OperatorCalculus.Coeff g) (hu : IsUnit (g u)) :
    ho.map (𝒞.cx.map f) = 0 := by
  obtain ⟨k, f', ⟨e⟩, zf⟩ := h
  obtain ⟨χ, e', zχ⟩ := exists_contract (B.coeff 𝒞) hu
  have s : 𝒞.cx.map (u ^ k • f) = g (u ^ k) • 𝒞.cx.map f := HomologicalComplex.hom_ext _ _ fun _ => 𝒞.smul _ _
  have : χ ≫ 𝒞.cx.map f' = 0 := HomologicalComplex.hom_ext _ _ fun j => by
    rw [HomologicalComplex.comp_f]
    by_cases l : j ≥ t
    · rw [show (𝒞.cx.map f').f j = 0 from (congrArg 𝒞.F.map (zf j l)).trans (𝒞.F.map_zero _ _)]; exact Limits.comp_zero
    · rw [zχ j fun i _ => z i (by omega)]; exact Limits.zero_comp
  have := congrArg ho.map this
  rwa [ho.map_comp, ← ho_eq.1 e', ← ho_eq.1 ⟨𝒞.F.mapHomotopy e⟩, ho.map_id, Category.id_comp, s, ho.map_smul, ho.map_zero, map_pow, (hu.pow k).smul_eq_zero] at this

theorem _root_.ArtinAllFields.EF.Sh.Betti.isHomotopyEquivalence_coeff_map (B : Betti u (mappingCone f) 0) {C : Type} [CommRing C] {g : A →+* C} (𝒞 : ArtinAllFields.OperatorCalculus.Coeff g) (hu : IsUnit (g u)) :
    IsHomotopyEquivalence (𝒞.cx.map f) := by
  obtain ⟨χ, e, z⟩ := exists_contract (B.coeff 𝒞) hu
  obtain rfl : χ = 0 := HomologicalComplex.hom_ext _ _ fun j => z j fun _ _ => rfl
  exact (HomologicalComplex.isIso_quotient_map_iff_homotopyEquivalences _).1 <|
    (Pretriangulated.Triangle.isZero₃_iff_isIso₁ _ (HomotopyCategory.mappingCone_triangleh_distinguished (𝒞.cx.map f))).1 <|
      ((HomotopyCategory.isZero_quotient_obj_iff _).2 e).of_iso (ho.mapIso (mappingCone.mapHomologicalComplexIso f 𝒞.F).symm)

theorem betti_iso (B : Betti u Y ρ) (e : ho.obj Y ≅ ho.obj Y') : Betti u Y' ρ :=
  B.retract (k := 0) ⟨(HomotopyCategory.homotopyEquivOfIso e).homotopyInvHomId.trans (.ofEq (by simp))⟩

theorem cone_comp (B : Betti u (mappingCone f) 0) {e : Y'⟦t⟧ ⟶ Z} (he : IsHomotopyEquivalence e) : Betti u (mappingCone (f⟦t⟧' ≫ e)) 0 := by
  let P : ObjectProperty (HomotopyCategory (ModuleCat.{0} A) (.up ℤ)) := fun Z => Betti u Z.as 0
  have : P.IsClosedUnderIsomorphisms := ⟨fun e h => betti_iso h e⟩
  have : P.IsStableUnderShift ℤ := ⟨fun t => ⟨fun Z h => betti_iso (betti_shift (ρ := 0) h t) ((ho.commShiftIso t).app Z.as)⟩⟩
  have c {Y Y' : ArtinAllFields.OperatorCalculus.Cx A} (f : Y ⟶ Y') : P.trW (ho.map f) ↔ Betti u (mappingCone f) 0 :=
    P.trW_iff_of_distinguished _ (HomotopyCategory.mappingCone_triangleh_distinguished f)
  have := (HomologicalComplex.isIso_quotient_map_iff_homotopyEquivalences _).2 he
  rw [← c, ho.map_comp, P.trW.cancel_right_of_respectsIso]
  exact (P.trW.arrow_mk_iso_iff (Arrow.isoOfNatIso (ho.commShiftIso t) (.mk f))).2 (P.trW.shift ((c f).2 B) t)

theorem betti_zero (B : Betti u Y ρ) (ab : Above t Y) (h : ∀ j, ∃ k : ℕ, ∀ v, (Y.d j (j + 1)).hom v = 0 → ∃ w, (Y.d (j - 1) j).hom w = u ^ k • v) : Betti u Y 0 := by
  intro j
  induction j using down t with
  | top j l => exact ⟨0, rankAt_id_iff_exists_fac.2 ⟨0, 0, 0, 0, fun _ => ab j l _⟩⟩
  | step j ih => ?_
  obtain ⟨k, φ, e, z⟩ := ih.imp fun _ => rank_iff.1
  obtain ⟨l, ψ, e', s, y, hy⟩ := (B j).imp fun _ => rank_iff.1
  obtain ⟨m, h⟩ := h j
  choose w hw using fun a => h ((φ.f j).hom (y a)) (by rw [d_map, fac_zero.1 z]; rfl)
  obtain ⟨χ, e'', z⟩ := rank_iff.1 ((rankAt_id_iff_exists_fac (f := u ^ m • ψ ≫ φ) (j := j)).2 ⟨ModuleCat.ofHom (∑ a, (s a).smulRight (w a)), 0,
    fac_zero.2 (by ext v; simp [hy, hw, Finset.smul_sum, smul_smul, mul_comm])⟩)
  exact ⟨m + l + k, rank_iff.2 ⟨χ, by simp [ho_eq, ← ho_eq.1 e, ← ho_eq.1 e', ← ho_eq.1 e'']; module, z⟩⟩

theorem htpy_cycle {φ : Y ⟶ Y} (h : Htpy (u • 𝟙 _) φ) (i) (e : i + 1 = j) {v} (z : (Y.d j (j + 1)).hom v = 0) : ∃ w, (Y.d i j).hom w = u • v - (φ.f j).hom v := by
  obtain ⟨h, k⟩ := Tot.htpy_iff.1 h
  exact ⟨(h j i).hom v, eq_sub_of_add_eq (by simpa [z] using congr($((k i j _ e rfl).symm).hom v))⟩

theorem cone_zero {ρ'} (B : Betti u Y ρ) (B' : Betti u Y' ρ') (ab : Above t Y) (ab' : Above t Y')
    (h : ∀ J : ℤ, ∃ (k : ℕ) (φ ψ : _), Htpy (u ^ k • 𝟙 Y) φ ∧ Htpy (u ^ k • 𝟙 Y') ψ ∧ ∀ j ≥ J, ∃ L : Y'.X j →ₗ[A] Y.X j,
      (∀ v, L ((f.f j).hom v) = (φ.f j).hom v) ∧ ∀ v, (f.f j).hom (L v) = (ψ.f j).hom v) : Betti u (mappingCone f) 0 := by
  have ext {j} {v w : (mappingCone f).X j} (a : ((mappingCone.fst f).1.v j (j + 1) rfl).hom v = ((mappingCone.fst f).1.v j (j + 1) rfl).hom w)
      (b : ((mappingCone.snd f).v j j (add_zero j)).hom v = ((mappingCone.snd f).v j j (add_zero j)).hom w) : v = w := by
    have e (v) := congr($(mappingCone.id_X f j _ rfl).hom v)
    refine (e v).symm.trans (.trans ?_ (e w))
    simp only [ModuleCat.hom_add, ModuleCat.hom_comp, LinearMap.add_apply, LinearMap.comp_apply, a, b]
  refine betti_zero (t := t) (B.cone B' f) (fun j l v => ext (by rw [map_zero]; exact ab _ (by omega) _) (by rw [map_zero]; exact ab' _ l _)) fun j => ?_
  obtain ⟨k, φ, ψ, hφ, hψ, h⟩ := h j
  obtain ⟨L, l₁, l₂⟩ := h j le_rfl
  obtain ⟨L', m₁, m₂⟩ := h (j + 1) (by omega)
  generalize hc : u ^ k = c at hφ hψ
  have dL (y) : (Y.d j (j + 1)).hom ((φ.f j).hom (L y)) = (φ.f _).hom (L' ((Y'.d j (j + 1)).hom y)) := by rw [d_map, ← m₁, ← d_map, l₂, d_map, ← m₂, m₁]
  have sq {Y : ArtinAllFields.OperatorCalculus.Cx A} {φ} (h : Htpy (c • 𝟙 Y) φ) : Htpy ((c * c) • 𝟙 Y) (φ ≫ φ) := by simp [ho_eq, ← ho_eq.1 h, smul_smul]
  have key (x y) (a : (Y.d (j + 1) (j + 1 + 1)).hom x = 0) (b : (f.f _).hom x + (Y'.d j (j + 1)).hom y = 0) :
      ∃ x' y', -(Y.d j (j + 1)).hom x' = c ^ 4 • x ∧ (f.f j).hom x' + (Y'.d (j - 1) j).hom y' = c ^ 4 • y := by
    replace b := eq_neg_of_add_eq_zero_right b
    obtain ⟨w, hw⟩ := htpy_cycle (sq hφ) j rfl a
    obtain ⟨x₁, e₁⟩ : ∃ x₁, (Y.d j (j + 1)).hom x₁ = (c * c) • x := ⟨w - (φ.f j).hom (L y), by simp [hw, dL, b, m₁]⟩
    obtain ⟨y₁, e₂⟩ : ∃ y₁, y₁ = (c * c) • y + (f.f j).hom x₁ := ⟨_, rfl⟩
    have z : (Y'.d j (j + 1)).hom y₁ = 0 := by simp [e₂, d_map, e₁, b]
    obtain ⟨y', e₃⟩ := htpy_cycle (sq hψ) (j - 1) (by simp) z
    refine ⟨(φ.f j).hom (L y₁) - (c * c) • x₁, y', by simp [dL, z, e₁]; module, ?_⟩
    rw [e₃, map_sub, ← l₁, l₂, l₂]; simp [e₂]; module
  have d₁ (i j k a b v) := congr($(mappingCone.d_fst_v f i j k a b).hom v)
  have d₂ (i j a v) := congr($(mappingCone.d_snd_v f i j a).hom v)
  simp only [ModuleCat.hom_add, ModuleCat.hom_neg, ModuleCat.hom_comp, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.comp_apply] at d₁ d₂
  refine ⟨k * 4, fun v z => ?_⟩
  obtain ⟨x, y, a, b⟩ := key _ _ (neg_eq_zero.1 ((d₁ j _ _ rfl rfl v).symm.trans (by rw [z, map_zero]))) ((d₂ j _ rfl v).symm.trans (by rw [z, map_zero]))
  have e : j - 1 + 1 = j := by simp
  obtain ⟨w, rfl, rfl⟩ : ∃ w, ((mappingCone.fst f).1.v _ _ e).hom w = x ∧ ((mappingCone.snd f).v _ _ (add_zero _)).hom w = y :=
    ⟨((mappingCone.inl f).v j (j - 1) (by omega)).hom x + ((mappingCone.inr f).f _).hom y, by
      simp only [map_add, ← LinearMap.comp_apply, ← ModuleCat.hom_comp]; simp⟩
  rw [pow_mul, hc]
  exact ⟨w, ext (by rwa [d₁ _ _ _ e, map_smul]) (by rwa [d₂ _ _ e, map_smul])⟩

end ArtinAllFields.EF.Sh.Kunneth₂
