import Mathlib
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Points.MovedPointDefs
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Measures.Word
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Reflection.SemilinearFamily

noncomputable section
namespace ArtinAllFieldsProofs.ConjugatedBruhatMaps
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing ArtinAllFields ArtinAllFields.Fld.Lev ArtinAllFields.CyclicPatchedModules

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {n : ℕ} {O Γ R : Type} [CommRing O] [IsCoef p O]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommRing R] [IsCNL R] {Pa : Patched E O}

theorem augIdeal_map_const {A : Type} [CommRing A] {r : ℕ} (g : Fin r → A) {M : ℕ → Type} [∀ m, AddCommGroup (M m)]
    [∀ m, Module A (M m)] {z : ∀ m, M m} (h : ∀ m, z m ∈ Ideal.span (Set.range g) • (⊤ : Submodule A (M m))) :
    z ∈ ((Ideal.span (Set.range g)).map (Pi.constRingHom ℕ A)) • (⊤ : Submodule (ℕ → A) (∀ m, M m)) := by
  choose w hw using fun m => mem_seq g (h m)
  have : z = ∑ k, Pi.constRingHom ℕ A (g k) • fun m => w m k := by
    funext m; simp [hw m, Finset.sum_apply]
  rw [this]
  exact sum_mem fun k _ => Submodule.smul_mem_smul (Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_range_self k))) trivial

theorem seq_res {A : Type} [CommRing A] {φ : A →+* A} {X : ArtinAllFields.CyclicPatchedModules.Cx A} {𝔞 : Ideal A} (fg : 𝔞.FG) (M : Mat X ((twist φ).obj X))
    (L : X ⟶ X) {i : ℤ} (h : ∀ x, dn φ (X.X i) (M i i x) - L.f i x ∈ 𝔞 • (⊤ : Submodule A (X.X i)))
    (x : (ArtinAllFields.OperatorCalculus.pi fun _ : ℕ => X).X i) :
    dn (φ.compLeft ℕ) ((ArtinAllFields.OperatorCalculus.pi fun _ : ℕ => X).X i) (pm φ M i i x) - (ArtinAllFields.OperatorCalculus.piMap fun _ : ℕ => L).f i x
      ∈ 𝔞.map (Pi.constRingHom ℕ A) • (⊤ : Submodule (ℕ → A) ((ArtinAllFields.OperatorCalculus.pi fun _ : ℕ => X).X i)) := by
  obtain ⟨r, g, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 fg
  exact augIdeal_map_const g (M := fun _ : ℕ => X.X i) fun m => h (x m)

variable {δ : S.Tor (n + 1) →ₜ* Γ} {e : ℕ → Bool} {𝒮 : Set (S.Fam (n + 1))} {v : S.primes}
  {b : S.𝔸 O (n + 1)} {τ : Γ →ₜ* Γ} {w : ℕ → List (S.LevelClassGroup → Iwasawa O Γ)}

theorem bruhat_main (H : Pa.Imports) (hS : S.Full) (sup : S.IsSupport 𝒮) (ign : S.Ignores 𝒮 v)
    (hb : ∀ I, S.IsFamily I → ¬ (I ∈ S.ends e (n + 1) ↔ I ∈ 𝒮) → b ∈ S.famIdeal O I) (inv : ∀ x, τ (τ x) = x)
    (hw : ∀ m, ∀ l ∈ w m, IsLetter l ∧ push O τ ∘ l = l) {y : (ℕ → Iwasawa O Γ) →+* R} {s : R →+* R} (hs : s.comp y = movedPointPullback y τ)
    (invol : ∀ r, s (s r) = r) {β : R} (hβ : β = (base y).pull δ b * s ((base y).pull δ b))
    (wild : v.1.place ∈ pPlaces p) {i : Fin n} (hτ : τ.comp δ = δ.comp (S.perm v (.swap i.castSucc i.succ)))
    (root : ∀ x, ∃ h, τ x = x * δ (S.coroot v i.castSucc i.succ h)) {I : Ideal R}
    (hI : I = (augIdeal O (Set.range (δ.comp (S.coroot v i.castSucc i.succ)))).map (base y)) (congr : ∀ r, s r - r ∈ I)
    (m : ArtinAllFields.OperatorCalculus.Summand y (Pa.onSeq δ e w)) :
    ∃ (a : Fin (v.1.place.locDeg F.G + 1) → R) (k : ℕ) (M : _ → Mat m.P _), IsBruhat s I a ((p * β) ^ k) M ∧
      ∀ f : End (ArtinAllFields.OperatorCalculus.pi fun _ : ℕ => (Pa.ch δ).Y (S.ends e (n + 1))),
        ((∃ q ∉ S, ∃ i, f = ArtinAllFields.OperatorCalculus.seq fun _ => (Pa.ch δ).hecke _ (F.prime q) i) ∨
          ∃ l : ℕ → S.LevelClassGroup → Iwasawa O Γ, (∀ m, IsLetter (l m) ∧ push O τ ∘ l m = l m) ∧ f = ArtinAllFields.OperatorCalculus.seq fun m => (Pa.ch δ).Z _ S (l m)) →
        ∀ J, J.card = v.1.place.locDeg F.G → Inter ⊥ (v.1.place.locDeg F.G) (M J) (m.act f) ((twist s).map (m.act f)) := by
  obtain ⟨a₀, k₀, M₀, hM, hi⟩ := (H.at' hS Γ).bruhat δ 𝒮 v sup ign wild i τ inv hτ root
  obtain ⟨k', f₀, g₀, fg, -, op⟩ := H.equiv_off hS (δ := δ) (isSupport_ends e) sup hb
  let d := v.1.place.locDeg F.G
  let φ := (push O τ).toRingHom
  let Φ : (ℕ → Iwasawa O Γ) →+* (ℕ → Iwasawa O Γ) := φ.compLeft ℕ
  have hsΦ : ∀ c, s (y c) = y (Φ c) := fun c => DFunLike.congr_fun hs c
  let C := Pa.ch δ
  let Y := C.Y (S.ends e (n + 1))
  let M₁ (J : Finset (Fin (d + 1))) : Mat Y ((twist φ).obj Y) := conj f₀ g₀ (M₀ J)
  let A (J : Finset (Fin (d + 1))) := sm hsΦ invol m (pm φ (M₁ J))
  let a : Fin (d + 1) → R := fun j => base y (a₀ j)
  have top₁ : M₁ Finset.univ = 0 := by
    funext i j; simp [M₁, conj, hM.top]
  have rel₁ (J : Finset (Fin (d + 1))) (i j : ℤ) (e : i + J.card + 1 = j) :
      comm J.card (M₁ J) i j = ∑ l ∈ Jᶜ, (kosSign J l * a₀ l) • M₁ (insert l J) i j := by
    rw [conj_comm f₀ g₀ _ _ e]
    show (((twist φ).map g₀).f j).hom ∘ₗ comm J.card (M₀ J) i j ∘ₗ (f₀.f i).hom = _
    rw [hM.rel J i j e]
    refine LinearMap.ext fun x => ?_
    refine (congrArg (ModuleCat.Hom.hom _) (LinearMap.sum_apply _ _ _)).trans ((map_sum _ _ _).trans
      (((LinearMap.sum_apply _ _ _).trans (Finset.sum_congr rfl fun l _ => ?_)).symm))
    exact (map_smul (((twist φ).map g₀).f j).hom _ _).symm
  have ch₀ (J : Finset (Fin (d + 1))) (hJ : J.card = d) : IsChainMapMod ⊥ (d : ℤ) (M₀ J) := fun i j e => by
    rw [← hJ] at e ⊢
    rw [hM.rel J i j e]
    refine sum_mem fun l hl => ?_
    have : insert l J = Finset.univ := Finset.eq_univ_of_card _ (by simp [Finset.mem_compl.1 hl, hJ])
    refine Submodule.smul_mem _ _ ?_
    rw [this, hM.top]; exact zero_mem _
  have ch₁ (J : Finset (Fin (d + 1))) (hJ : J.card = d) : IsChainMapMod ⊥ (d : ℤ) (pm φ (M₁ J)) := fun i j e => by
    rw [comm_twistPowerMat]
    have : comm (d : ℤ) (M₁ J) i j = 0 := by
      have h0 := ch₀ J hJ i j e
      rw [Submodule.bot_smul, Submodule.mem_bot] at h0
      rw [conj_comm f₀ g₀ _ _ e]
      show (((twist φ).map g₀).f j).hom ∘ₗ comm (d : ℤ) (M₀ J) i j ∘ₗ (f₀.f i).hom = 0
      rw [h0, LinearMap.zero_comp, LinearMap.comp_zero]
    rw [Submodule.bot_smul, Submodule.mem_bot]
    refine LinearMap.ext fun x => funext fun c => ?_
    exact DFunLike.congr_fun this (x c)
  have op₁ (J : Finset (Fin (d + 1))) (hJ : J.card = d) (o : Name S S (Iwasawa O Γ))
      (h : Inter ⊥ d (M₀ J) (C.op 𝒮 o) ((twist φ).map (C.op 𝒮 o))) :
      Inter ⊥ d (M₁ J) (C.op _ o) ((twist φ).map (C.op _ o)) :=
    conj_inter f₀ g₀ (ch₀ J hJ) (op o).1 (op o).2 h
  have letter (J : Finset (Fin (d + 1))) (hJ : J.card = d) (l : S.LevelClassGroup → Iwasawa O Γ) (hl : IsLetter l) (fix : push O τ ∘ l = l) :
      Inter ⊥ d (M₁ J) (C.Z _ S l) ((twist φ).map (C.Z (S.ends e (n + 1)) S l)) :=
    op₁ J hJ (.zeta S le_rfl l hl) (by
      have := (hi J hJ).1 l hl
      rwa [show φ ∘ l = l from fix] at this)
  have word (J : Finset (Fin (d + 1))) (hJ : J.card = d) (c : ℕ) :
      Inter ⊥ d (M₁ J) (Pa.on δ e (w c)) ((twist φ).map (Pa.on δ e (w c))) := by
    have gen : ∀ L : List (S.LevelClassGroup → Iwasawa O Γ), (∀ l ∈ L, IsLetter l ∧ push O τ ∘ l = l) →
        Inter ⊥ d (M₁ J) (L.map fun l => (End.of (C.Z (S.ends e (n + 1)) S l) : End Y)).prod
          ((twist φ).map (L.map fun l => (End.of (C.Z (S.ends e (n + 1)) S l) : End Y)).prod) := by
      intro L hL
      induction L with
      | nil =>
        simp only [List.map_nil, List.prod_nil, End.one_def, CategoryTheory.Functor.map_id]; exact .one
      | cons l L ih =>
        simp only [List.map_cons, List.prod_cons, End.mul_def, Functor.map_comp, End.of]
        exact (ih fun l' h' => hL l' (List.mem_cons_of_mem l h')).mul
          (letter J hJ l (hL l List.mem_cons_self).1 (hL l List.mem_cons_self).2)
    exact gen (w c) (hw c)
  have inter (J : Finset (Fin (d + 1))) (hJ : J.card = d) (f : End (ArtinAllFields.OperatorCalculus.pi fun _ : ℕ => Y))
      (hf : (∃ q ∉ S, ∃ i, f = ArtinAllFields.OperatorCalculus.seq fun _ => C.hecke _ (F.prime q) i) ∨
          ∃ l : ℕ → S.LevelClassGroup → Iwasawa O Γ, (∀ m, IsLetter (l m) ∧ push O τ ∘ l m = l m) ∧ f = ArtinAllFields.OperatorCalculus.seq fun m => C.Z _ S (l m)) :
      Inter ⊥ d (A J) (m.act f) ((twist s).map (m.act f)) := by
    refine inter_sm_act hsΦ invol m (ch₁ J hJ) (inter_pm_piMap φ fun c => word J hJ c) ?_
    rcases hf with ⟨q, hq, i, rfl⟩ | ⟨l, hl, rfl⟩
    · exact inter_pm_piMap φ fun _ => op₁ J hJ (.hecke q hq i) ((hi J hJ).2 q hq i)
    · exact inter_pm_piMap φ fun c => letter J hJ _ (hl c).1 (hl c).2
  have relA (J : Finset (Fin (d + 1))) (i j : ℤ) (e : i + J.card + 1 = j) :
      comm J.card (A J) i j = ∑ l ∈ Jᶜ, (kosSign J l * a l) • A (insert l J) i j := by
    have h : comm J.card (pm φ (M₁ J)) i j = ∑ l ∈ Jᶜ, (fun _ : ℕ => kosSign J l * a₀ l) • pm φ (M₁ (insert l J)) i j := by
      rw [comm_twistPowerMat]
      refine LinearMap.ext fun x => funext fun c => ?_
      refine (DFunLike.congr_fun (rel₁ J i j e) (x c)).trans ?_
      generalize Jᶜ = T
      induction T using Finset.induction_on with
      | empty => rfl
      | insert l T hl ih =>
        rw [Finset.sum_insert hl, Finset.sum_insert hl]
        exact congrArg₂ (· + ·) rfl ih
    rw [comm_summandMap hsΦ invol m _ _ e, h, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smulₛₗ]
    show y (Pi.constRingHom ℕ _ (kosSign J l * a₀ l)) • _ = (_ * base y (a₀ l)) • _
    rw [map_mul, map_mul, map_intCast, map_intCast]
    rfl
  let 𝔞 := augIdeal O (Set.range (δ.comp (S.coroot v i.castSucc i.succ)))
  let L₀ : Y ⟶ Y := ((p : Iwasawa O Γ) ^ k₀) • (f₀ ≫ g₀)
  let L := ArtinAllFields.OperatorCalculus.piMap fun _ : ℕ => L₀
  let u := (base y).pull δ b
  let c₀ : R := (p : R) ^ k₀ * u ^ k'
  have hL : ArtinAllFields.OperatorCalculus.Htpy (m.act L) (c₀ • 𝟙 m.P) := by
    obtain ⟨h⟩ := fg
    have hh := ArtinAllFields.OperatorCalculus.htpy_piMap (f := fun _ : ℕ => L₀)
      (g := fun _ : ℕ => ((p : Iwasawa O Γ) ^ k₀) • push O δ b ^ k' • 𝟙 Y) fun _ => ⟨h.smul _⟩
    obtain ⟨h2⟩ := hh
    have key : m.ι ≫ (ArtinAllFields.OperatorCalculus.hat y).cx.map (ArtinAllFields.OperatorCalculus.piMap fun _ : ℕ => ((p : Iwasawa O Γ) ^ k₀) • push O δ b ^ k' • 𝟙 Y) ≫ m.π = c₀ • 𝟙 m.P := by
      simp only [smul_smul, ArtinAllFields.OperatorCalculus.piMap_smul, ArtinAllFields.OperatorCalculus.piMap_id, ArtinAllFields.OperatorCalculus.Coeff.coeffComplex_map_smul, CategoryTheory.Functor.map_id,
        Linear.smul_comp, Linear.comp_smul, Category.id_comp, m.ι_π]
      congr 1
      rotate_left
      rotate_left
      · skip
        show base y ((p : Iwasawa O Γ) ^ k₀ * push O δ b ^ k') = _
        rw [map_mul, map_pow, map_pow, map_natCast]
        rfl
      · rw [show (ArtinAllFields.OperatorCalculus.piMap fun _ : ℕ => 𝟙 Y) = 𝟙 (ArtinAllFields.OperatorCalculus.pi fun _ : ℕ => Y) from HomologicalComplex.hom_ext _ _ fun _ => rfl,
          CategoryTheory.Functor.map_id, Category.id_comp, m.ι_π]
    rw [← key]
    exact ⟨((Functor.mapHomotopy (ArtinAllFields.OperatorCalculus.hat y).F h2).compLeft m.ι).compRight m.π |>.trans (.ofEq (by simp)) |>
      (Homotopy.ofEq (by simp [ArtinAllFields.OperatorCalculus.Summand.act, L])).trans⟩
  obtain ⟨D, Dnull, Dres⟩ := exists_lift invol m congr hL
  have res₁ (i : ℤ) (x : Y.X i) : dn φ (Y.X i) (M₁ ∅ i i x) - L₀.f i x ∈ 𝔞 • (⊤ : Submodule (Iwasawa O Γ) (Y.X i)) := by
    refine Compression₂.mem_eq (small_map (g₀.f i).hom (hM.res i (f₀.f i x))) ?_
    simp [M₁, conj, L₀, dn, untwist]
    exact ((map_sub (g₀.f i).hom _ _).trans (congrArg₂ (fun a b : Y.X i => a - b) rfl (map_smul (g₀.f i).hom _ _))).symm
  have fg𝔞 : 𝔞.FG := IsNoetherian.noetherian _
  have eI : (𝔞.map (Pi.constRingHom ℕ _)).map y ≤ I := by rw [Ideal.map_map, hI]
  have resA := fun (i : ℤ) (x : m.P.X i) => summandMap_sub_act_mem_smul_top hsΦ invol m eI congr L (seq_res fg𝔞 (M₁ ∅) L₀ (res₁ _)) x
  let K := k₀ + k'
  let r : R := (p : R) ^ (K - k₀) * u ^ (K - k') * s u ^ K
  let M (J : Finset (Fin (d + 1))) : Mat m.P ((twist s).obj m.P) := r • if J = ∅ then A J - mat D else A J
  have Dcomm (i j : ℤ) (e : i + (0 : ℤ) + 1 = j) : comm 0 (mat D) i j = 0 := by
    simpa using isCh_zero_mat (𝔟 := (⊥ : Ideal R)) D i j e
  refine ⟨a, K, M, ⟨invol, congr, fun l => ?_, fun J i j e => ?_, ?_, fun i x => ?_⟩, fun f hf J hJ => ?_⟩
  · rw [hI]; exact Ideal.mem_map_of_mem _ (hM.mem l)
  · have hr : ArtinAllFields.CyclicPatchedModules.comm J.card (M J) i j = r • ArtinAllFields.CyclicPatchedModules.comm J.card (A J) i j := by
      by_cases h : J = ∅
      · subst h
        have z : ArtinAllFields.CyclicPatchedModules.comm ((∅ : Finset (Fin (d + 1))).card : ℤ) (mat D) i j = 0 := Dcomm i j (by simpa using e)
        simp only [M, if_true, ArtinAllFields.CyclicPatchedModules.comm, ArtinAllFields.CyclicPatchedModules.comp, Pi.sub_apply, Pi.smul_apply, LinearMap.smul_comp, LinearMap.comp_smul,
          LinearMap.sub_comp, LinearMap.comp_sub] at z ⊢
        rw [sub_eq_zero.1 z, smul_comm _ r, ← smul_sub, smul_sub (Int.negOnePow _), sub_sub_sub_cancel_right]
      · simp only [M, if_neg h, ArtinAllFields.CyclicPatchedModules.comm, ArtinAllFields.CyclicPatchedModules.comp, Pi.sub_apply, Pi.smul_apply, LinearMap.smul_comp, LinearMap.comp_smul]
        rw [smul_comm _ r, ← smul_sub]
    rw [hr, relA J i j e, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [M, if_neg (Finset.insert_ne_empty l J), Pi.smul_apply]
    rw [smul_comm]
  · funext i j
    have z : A Finset.univ i j = 0 := by
      show smE hsΦ invol m i j (pm φ (M₁ Finset.univ) i j) = 0
      rw [top₁]
      exact (congrArg _ (LinearMap.ext fun _ => rfl : pm φ (0 : Mat Y ((twist φ).obj Y)) i j = 0)).trans (map_zero _)
    show (r • if (Finset.univ : Finset (Fin (d + 1))) = ∅ then A Finset.univ - mat D else A Finset.univ) i j = 0
    rw [if_neg Finset.univ_nonempty.ne_empty, Pi.smul_apply, Pi.smul_apply, z, smul_zero]
  · show dn s (m.P.X i) (M ∅ i i x) - _ ∈ _
    have e1 : dn s (m.P.X i) (M ∅ i i x) = s r • (dn s _ (A ∅ i i x) - dn s _ ((D.f i).hom x)) := by
      refine Eq.trans (congrArg (dn s (m.P.X i)) (show M ∅ i i x = r • (A ∅ i i x - (D.f i).hom x) from ?_)) ?_
      · simp only [M, if_true, Pi.smul_apply, Pi.sub_apply, mat_same, LinearMap.smul_apply, LinearMap.sub_apply]
      · exact (map_smulₛₗ (dn s (m.P.X i)) r _).trans (congrArg (s r • ·) (map_sub (dn s (m.P.X i)) _ _))
    have e2 : ((p : R) * β) ^ K = r * c₀ := by
      rw [hβ]; simp only [r, c₀]
      rw [show ((p : R) ^ (K - k₀) * u ^ (K - k') * s u ^ K) * ((p : R) ^ k₀ * u ^ k') =
        ((p : R) ^ (K - k₀) * (p : R) ^ k₀) * (u ^ (K - k') * u ^ k') * s u ^ K by ring, ← pow_add, ← pow_add,
        Nat.sub_add_cancel (Nat.le_add_right _ _), Nat.sub_add_cancel (Nat.le_add_left _ _), mul_pow, mul_pow]
      ring
    have t1 := Submodule.smul_mem _ (s r) (sub_mem (resA i x) (Dres i x))
    have t2 : (s r - r) • c₀ • x ∈ I • (⊤ : Submodule R (m.P.X i)) := Submodule.smul_mem_smul (congr r) trivial
    refine Compression₂.mem_eq (add_mem t1 t2) ?_
    rw [e1, e2, mul_smul, sub_smul]
    simp [smul_sub]
    abel
  · have h := inter J hJ f hf
    have hD : J = ∅ → Inter ⊥ (d : ℤ) (mat D) (m.act f) ((twist s).map (m.act f)) := fun hJ0 => by
      have d0 : (d : ℤ) = 0 := by rw [show d = J.card from hJ.symm, hJ0]; rfl
      rw [d0]
      refine inter_iff.2 fun i j e => sub_mem ?_ ?_
      · exact Compression₂.pre (m.act f) (Dnull i j e)
      · exact Compression₂.post ((twist s).map (m.act f)) (Dnull i j e)
    refine inter_iff.2 fun i j e => ?_
    by_cases h0 : J = ∅
    · refine Compression₂.mem_eq (Submodule.smul_mem _ r (sub_mem (h.entry i j e) ((hD h0).entry i j e))) ?_
      simp only [M, if_pos h0, Pi.smul_apply, Pi.sub_apply, LinearMap.smul_comp, LinearMap.comp_smul, LinearMap.sub_comp,
        LinearMap.comp_sub, smul_sub]
      abel
    · refine Compression₂.mem_eq (Submodule.smul_mem _ r (h.entry i j e)) ?_
      simp only [M, if_neg h0, Pi.smul_apply, LinearMap.smul_comp, LinearMap.comp_smul, smul_sub]

end ArtinAllFieldsProofs.ConjugatedBruhatMaps
