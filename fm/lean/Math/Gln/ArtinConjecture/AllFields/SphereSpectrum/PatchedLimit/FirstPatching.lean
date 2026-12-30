import Gln.ArtinConjecture.AllFields.SphereSpectrum.PatchedLimit.StageDefs
import Gln.ArtinConjecture.AllFields.SphereSpectrum.PatchedLimit.SecondPatching
import Gln.ArtinConjecture.AllFields.SphereSpectrum.PatchedLimit.WeightTwist
import Gln.ArtinConjecture.AllFields.SphereSpectrum.Patching.IteratedPatching
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Stages.Characters
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ArtinAllFields.SphereSpectrum.Lim
open CategoryTheory ArtinSoluble Iwasawa IsLocalRing Ch
open ArtinAllFields.SphereSpectrum.Pat (DGModule LinearComplexDiagram Patched mono)
open ArtinAllFields.Pat (StageIndex₂ StageUltrafilter₃ OO Qt StageRing pw ultraLimitHom)
open MonoidAlgebra (single mapRingHom)
attribute [local instance 10] Fintype.ofFinite
variable {p j N : ℕ} {W A A₀ Γ J : Type} [CommRing W] [CommRing A] [CommRing A₀] [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [SmallCategory J]

theorem Grid.at_apply [PComplete p W] (G : Grid Γ J) (c) {Q : Type} (ρ : Iwasawa W Γ →+* Module.End A (Q → A)) (pr : G.Q c → Q) (w : W → A) {χ : Γ → A}
    {U : OpenSubgroup Γ} (sm : ∀ u ∈ U, χ u = 1) (hw : ∀ a f, ρ (algebraMap W _ a) f = w a • f)
    (hχ : ∀ t f x, ρ (of W t) f (pr x) = χ t * f (pr (G.q c t * x))) (μ f x) :
    ρ μ f (pr x) = ∑ g, w ((proj (U ⊓ G.U c) μ).coeff g) * (χ g.out * f (pr (G.q c g.out * x))) := by
  have k {ν} (m : ν ∈ augIdeal W (U ⊓ G.U c : OpenSubgroup Γ)) : ∀ f, ρ ν f (pr x) = 0 := by
    induction m using Submodule.span_induction with
    | mem _ m => obtain ⟨t, m, rfl⟩ := m; simp [hχ, sm t m.1, show G.q c t = 1 from m.2]
    | zero => simp
    | add _ _ _ _ a b => simp [a, b]
    | smul r _ _ a => rw [smul_eq_mul, mul_comm, _root_.map_mul]; exact fun _ => a _
  simpa [sub_eq_zero, hw, hχ] using k (sub_sum_mem _ μ) f

theorem Grid.act_taylor [Fact p.Prime] [PComplete p W] (G : Grid Γ J) (c) (y : Pt W Γ A) {U : OpenSubgroup Γ} (sm : ∀ u ∈ U, y (of W u) = 1) (μ f x) :
    G.act A c (y.taylor μ) f x = ∑ g, y (algebraMap W _ ((proj (U ⊓ G.U c) μ).coeff g)) * (y (of W g.out) * f (G.q c g.out * x)) :=
  G.at_apply c ((G.act A c).comp y.taylor) id (fun a => y (algebraMap W _ a)) sm (by simp) (by simp [Pt.taylor_of, Pt.coe_chr]) μ f x

variable [Fact p.Prime] [IsCoef p W] {Ω : Set StageIndex₂} {lev : J → ℕ}

theorem exists_isPat_first_patching [PComplete p A] {G : Grid Γ J} (ξ : (Ω → A₀) →+* A) (Y : ∀ a : StageIndex₂, OperatorCalculus.Cx (StageRing W Γ a.1)) {X : Ω → LinearComplexDiagram A₀ J} {Q : Ω → J → Type}
    {pr : ∀ a c, G.Q c → Q a c} (s : ∀ a : Ω, Near G (pr a) (Y a) (X a)) (bij : ∀ (a : Ω) c, lev c ≤ a.1.1 → Function.Bijective (pr a c))
    {w : W →+* A₀} (fin : w.Finite) (χ : Γ →* A₀) {U : OpenSubgroup Γ} (sm : ∀ u ∈ U, χ u = 1) (h : ∀ a, (s a).At w χ) (x : Pt (OO W) Γ A)
    (hw : ∀ f, x (algebraMap _ _ (ultraLimitHom W f)) = ξ fun a => w (f a)) (hχ : ∀ t, x (of _ t) = ξ fun _ => χ t) :
    ∃ t : Tens G x.taylor (ArtinAllFields.Pat.pat (ArtinAllFields.Pat.lim W Γ) Y) (LinearComplexDiagram.pat ξ X), t.IsTensorPatch (σ := Subtype.val) s := by
  have key (a c) := G.at_apply c (((s a).ρ c).comp (ArtinAllFields.Pat.red W Γ _)) (pr a c) w sm (by simp [ArtinAllFields.Pat.red_algebraMap, (h a).const])
    (by simp [ArtinAllFields.Pat.red_of, (h a).of])
  simp only [RingHom.comp_apply] at key
  refine exists_patched_tensor ξ Y _ _ Subtype.val_injective s (fun c => ?_) fun c r v q => ?_
  · obtain ⟨y, yw, yχ⟩ := exists_pt w χ U sm
    let _ := w.toAlgebra
    have : Module.Finite W A₀ := fin
    obtain ⟨m, e, sp⟩ := Module.Finite.exists_fin (R := W) (M := G.Q c → A₀)
    obtain ⟨l, a, ker⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian (comb ((G.act A₀ c).comp y.taylor) e).ker)
    have fp : HasPresentation (Fin m) (Fin l) ((G.act A₀ c).comp y.taylor) := ⟨e, fun v => by
      obtain ⟨r, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun W (x := v)).1 (sp.ge trivial)
      exact ⟨fun k => algebraMap W _ (r k), by
        rw [comb_apply]; congr 1; ext1 k
        rw [RingHom.comp_apply, Pt.taylor_algebraMap, yw, G.act_algebraMap]; rfl⟩, a, ker.symm⟩
    refine ⟨Fin m, Fin l, inferInstance, inferInstance, {a | lev c ≤ a.1.1}, fun f g e => ?_, fun a m => ⟨bij a c m,
      fp.map (ArtinAllFields.Pat.red_surjective W Γ _) (π := .funLeft A₀ A₀ (pr a c)) (bij a c m).comp_right fun μ f => funext fun q => ?_⟩⟩
    · have := hw fun a => if lev c ≤ a.1 then 1 else 0
      rw [ArtinAllFields.Pat.ultraLimitHom_congr (a := fun a => if lev c ≤ a.1 then (1 : W) else 0) (b := 1)
        (h := (ArtinAllFields.Pat.eventually_le (lev c)).mono fun _ m => if_pos m), map_one, map_one, map_one] at this
      rw [← one_mul (ξ f), ← one_mul (ξ g), this, ← map_mul, ← map_mul]
      congr 1; ext a; by_cases m : lev c ≤ a.1.1 <;> simp [m, e a]
    · simp [key, G.act_taylor c y (U := U) (by simpa [yχ]), yw, yχ]
  obtain ⟨μ, rfl⟩ := Function.Surjective.piMap (fun a : StageIndex₂ => ArtinAllFields.Pat.red_surjective W Γ a.1) r
  rw [G.act_taylor c x (U := U) fun u m => by rw [hχ, sm u m]; exact ξ.map_one]
  unfold Pi.map
  simp only [key, ArtinAllFields.Pat.lim_red, ArtinAllFields.Pat.coeff_limitIwasawa, hw, hχ, ← ξ.map_mul, ← map_sum, Finset.sum_fn]; rfl

variable [Algebra ℤ_[p] W] [StableData p] [Stable p] [Pat.StableUniv p] [Pat.StableOps p] [Pat.ChainData p] [Pat.ChainLaws p] {E : ImagQuad p} {F : Fld E}
  {S : F.Lev} {κ : ArtinAllFields.Pat.KroneckerClassFamily E W} {K α : Type} [SmallCategory K] {G : Grid (S.Tor (N + 1)) J} {v : J ⥤ K}

omit [StableData p] [Stable p] [Pat.StableUniv p] [Pat.StableOps p] [Pat.ChainData p] [Pat.ChainLaws p] in
theorem Z_zero (δ : S.Tor (N + 1) →ₜ* Γ) {l : S.LevelClassGroup → Iwasawa (OO W) Γ} {la} (ap : ArtinAllFields.Pat.Approx l la) (z : ∀ g, l g = 0) :
    ArtinAllFields.Pat.patchedMap (ArtinAllFields.Pat.lim W Γ) (ArtinAllFields.Pat.stZ κ δ .univ S la) = 0 := by
  have k (r) := Z_sum κ δ .univ (fun _ : Unit => r) (l := 0) (fun _ => ⟨⊤, by simp⟩) (fun _ => ap) (I := ⊥) (by simp [z])
  simp only [Fintype.sum_unique, Submodule.bot_smul, Submodule.mem_bot, sub_eq_zero] at k
  have := (k 1).symm.trans (k 0)
  rwa [one_smul, zero_smul] at this

section
variable {A₀' A' B₀ B D : Type} [CommRing A₀'] [CommRing A'] [CommGroup B₀] [CommGroup B] [Algebra (ZMod p) A₀] [Algebra (ZMod p) A] [Fintype D]
  [Algebra (ZMod (p ^ j)) A₀'] [Algebra (ZMod (p ^ j)) A'] {π : A₀' →+* A₀} {ϖ : A' →+* A} {β : B₀ →* A₀} {β' : B₀ →* A₀'} {γ : B →* A} {γ' : B →* A'}
  (su : Function.Surjective π) (th : IsThick p j ϖ γ' γ) {ξ : (Ω → A₀) →+* A} {ξ' : (Ω → A₀') →+* A'} (pt : Pat.Patchable p (fun _ => β) γ ξ)
  (red : ∀ a, ϖ (ξ' a) = ξ fun i => π (a i)) (mon : ∀ (b : Ω → B₀) c, ξ (fun i => β (b i)) = γ c → ξ' (fun i => β' (b i)) = γ' c)
  {w : W →+* A₀'} (L : Ω → Pat.Layer p β K α) {sc : D → A₀}
include su th red mon

omit [Algebra ℤ_[p] W] in
theorem first_aux (keep) (fin : w.Finite) (χ : Γ →* A₀') {U : OpenSubgroup Γ} (sm : ∀ u ∈ U, χ u = 1) (x : Pt (OO W) Γ A')
    (hw : ∀ f, x (algebraMap _ _ (ultraLimitHom W f)) = ξ' fun a => w (f a)) (hχ : ∀ t, x (of _ t) = ξ' fun _ => χ t) (μ : D → Iwasawa (OO W) Γ)
    (Y : ∀ a : StageIndex₂, OperatorCalculus.Cx (StageRing W Γ a.1)) (z : α → D → ∀ a, Y a ⟶ Y a) (Z : α → ∀ a, Y a ⟶ Y a) (G : Grid Γ J) (v : J ⥤ K) {Q : Ω → J → Type}
    (pr : ∀ a c, G.Q c → Q a c) (bij : ∀ (a : Ω) c, lev c ≤ a.1.1 → Function.Bijective (pr a c)) (C : Ω → LinearComplexDiagram A₀' J)
    (up : ∀ a : Ω, Near G (pr a) (Y a) (C a)) (dn : ∀ a : Ω, Near G (pr a) (Y a) ((L a).X.comap v)) (hu : ∀ a, (up a).At w χ)
    (hd : ∀ a, (dn a).At (π ∘ w) (π ∘ χ)) (r : ∀ a c, (C a).obj c →ₛₗ[π] (L a).X.obj (v.obj c))
    (rb : ∀ a c n y f, r a c ((up a).b c n y f) = (dn a).b c n y (π ∘ f))
    (op : ∀ a i c n y f, (L a).z i (v.obj c) ((dn a).b c n y f) = ∑ᶠ d, sc d • (dn a).b c n (((z i d a.1).f n).hom y) f)
    (int : ∀ a, Pat.Integral ((L a).X.lift.comap (Pat.ix B₀ v)) ((C a).cx (p ^ j) β') (((L a).X.comap v).cx p β) (fun c => (r a c.1).toAddMonoidHom) fun _ x => x)
    (fl : ∀ C X (s : Tens G x.taylor (ArtinAllFields.Pat.pat (ArtinAllFields.Pat.lim W Γ) Y) C) (t : Tens G (x.map ϖ).taylor (ArtinAllFields.Pat.pat (ArtinAllFields.Pat.lim W Γ) Y) X)
      (r : ∀ c, C.obj c →+ X.obj c), (∀ c n y f, r c (s.b c n y f) = t.b c n y (ϖ ∘ f)) → Pat.IsRed (C.cx (p ^ j) γ') (X.cx p γ) fun c => r c.1)
    (cg : ∀ i, ArtinAllFields.Pat.patchedMap (ArtinAllFields.Pat.lim W Γ) (Z i) - ∑ d, μ d • ArtinAllFields.Pat.patchedMap (ArtinAllFields.Pat.lim W Γ) (z i d) ∈
      RingHom.ker (x.map ϖ) • (⊤ : Submodule (Iwasawa (OO W) Γ) _))
    (hμ : ∀ i d, ϖ (x (μ d)) ≠ ξ (fun _ => sc d) → ArtinAllFields.Pat.patchedMap (ArtinAllFields.Pat.lim W Γ) (z i d) = 0) :
    Nonempty (Model j G (fun i => End.of (ArtinAllFields.Pat.patchedMap (ArtinAllFields.Pat.lim W Γ) (Z i))) v ϖ γ' x (.pat pt keep L)) := by
  have := pComplete p A
  have : PComplete p A' := .of_isNilpotent ⟨j, p_pow ..⟩
  obtain ⟨t', h'⟩ := exists_isPat_first_patching ξ' Y up bij fin χ sm hu x hw hχ
  obtain ⟨t, h⟩ := exists_isPat_first_patching ξ Y dn bij ((RingHom.Finite.of_surjective π su).comp fin) (π.toMonoidHom.comp χ) (U := U) (fun u m => by simp [sm u m]) hd
    (x.map ϖ) (fun f => (congrArg ϖ (hw f)).trans (red _)) fun t => (congrArg ϖ (hχ t)).trans (red _)
  choose ρ ρb ρk using fun c => h'.red h (Pt.taylor_map x ϖ) red c (r · c) (rb · c)
  have k := Pat.ChainLaws.patch (X := fun a => (L a).X.comap v) pt (fun a c => (L a).X.proj (v.obj c)) ((pt.isPat fun a => (L a).X).restrict v) int
    (fl _ _ t' t (fun c => (ρ c).toAddMonoidHom) ρb) (scalar_linearComplexDiagram _ _)
    (isUltraMap (C := C) (E := LinearComplexDiagram.pat ξ' C) th red mon (fun _ => .id) (fun _ => .id) fun _ _ _ _ => rfl) (.id _) ρk
  refine ⟨_, t', t, ρ, ρb, fun i => ⟨D, inferInstance, μ, _, cg i, fun c n y f => ?_⟩, k⟩
  refine (h.op c (fun a => (L a).z i (v.obj c)) (fun d _ => sc d) (z i)
    (fun a n y f => (op a i c n y f).trans (finsum_eq_sum_of_fintype _)) n y f).trans (Finset.sum_congr rfl fun d _ => ?_)
  by_cases e : ϖ (x (μ d)) = ξ fun _ => sc d
  · rw [e]
  · simp [hμ i d e]

set_option maxHeartbeats 1000000 in
theorem first (keep) (fin : w.Finite) (χ : S.Tor (N + 1) →* A₀') {U : OpenSubgroup _} (sm : ∀ u ∈ U, χ u = 1) {l : α → S.LevelClassGroup → S.𝔸 (OO W) (N + 1)}
    {l' : α → D → S.LevelClassGroup → S.𝔸 (OO W) (N + 1)} {la : α → D → ∀ a, ArtinAllFields.Pat.StageIdeles F a → StageRing W (S.Tor (N + 1)) a.1} (lt : ∀ i, CyclicPatchedModules.IsLetter (l i))
    (ap : ∀ i d, ArtinAllFields.Pat.Approx (l' i d) (la i d)) (M : ∀ a : Ω, StageModel j κ G v lev a (la · · a) sc π β' w χ (L a)) (x : Pt (OO W) (S.Tor (N + 1)) A')
    (hw : ∀ f, x (algebraMap _ _ (ultraLimitHom W f)) = ξ' fun a => w (f a)) (hχ : ∀ t, x (of _ t) = ξ' fun _ => χ t) (μ : D → S.𝔸 (OO W) (N + 1))
    (hμ : ∀ i d g, l' i d g ≠ 0 → ϖ (x (μ d)) = ξ fun _ => sc d) (hl : ∀ i g, ϖ (x (l i g)) = ϖ (x (∑ d, μ d * l' i d g))) :
    Nonempty (Model j G (fun i => End.of (((ArtinAllFields.Pat.real κ).ch (.id (S.Tor (N + 1)))).Z .univ S (l i))) v ϖ γ' x (.pat pt keep L)) := by
  have k := first_aux su th pt red mon L (sc := sc) keep fin χ sm x hw hχ μ (ArtinAllFields.Pat.stY W (.id (S.Tor (N + 1))) .univ)
    (fun i d => ArtinAllFields.Pat.stZ κ _ _ S (la i d)) (fun i => ArtinAllFields.Pat.stZ κ _ _ S (ArtinAllFields.Pat.approx (l i))) G v (fun a => (M a).pr) (fun a => (M a).bij)
    (fun a => (M a).C) (fun a => (M a).up) (fun a => (M a).dn) (fun a => (M a).up_at) (fun a => (M a).dn_at) (fun a => (M a).r) (fun a => (M a).r_b)
  replace k := k (fun a => (M a).op) fun a => (M a).integral
  have pw : ∃ n : ℕ, ∀ t, x (of _ t) ^ p ^ n = 1 := (IsFiniteZpModule.exists_pow_mem U).imp fun n m t => by
    rw [← map_pow, ← map_pow, hχ, sm _ (m t)]; exact ξ'.map_one
  replace k := k fun C X s t r => isRed_real (C := C) (X := X) (S := S) (N := N) (W := W) (G := G) (x := x) th r pw s t
  replace k := k fun i => (Z_sum κ (.id (S.Tor (N + 1))) .univ μ (lt i) (ap i) fun g => (RingHom.sub_mem_ker_iff (x.map ϖ)).2 (hl i g) :)
  replace k := k fun i d ne => (Z_zero (κ := κ) (.id (S.Tor (N + 1))) (ap i d) fun g => not_not.1 (mt (hμ i d g) ne) :)
  exact k
end

variable [NeZero j] [CharP (ResidueField W) p] [Algebra (ZMod p) (ResidueField W)] {P : Type} [CommRing P] [Nontrivial P] [CharP P p] [PerfectRing P p]
  [Algebra (ZMod p) P] {i e : ℕ}

set_option maxHeartbeats 800000 in
theorem first_witt (ν : S.Tor (N + 1) →ₜ* Γ) {co : α → S.LevelClassGroup → OO W} {τ : α → S.LevelClassGroup → S.Tor (N + 1)} (lc : ∀ b, IsLocallyConstant (co b))
    (ct : ∀ b, Continuous (τ b)) {la : α → Qt Γ i → ∀ a, ArtinAllFields.Pat.StageIdeles F a → StageRing W (S.Tor (N + 1)) a.1}
    (ap : ∀ b d, ArtinAllFields.Pat.Approx ({g | QuotientGroup.mk (ν (τ b g) ^ p ^ e) = d}.indicator fun g => algebraMap (OO W) _ (co b g)) (la b d))
    {a : OO W →+* P} {φ : (Ω → ResidueField W) →+* P}
    {ξ : (Ω → MonoidAlgebra (ResidueField W) (Qt Γ i)) →+* MonoidAlgebra P (Qt Γ i)} (hφ : ∀ x : StageIndex₂ → W, φ (fun i => residue W (x i)) = a (ultraLimitHom W x))
    (hξ : ∀ t (x : Ω → _), ξ (fun i => single t (x i)) = single t (φ x)) (pt : Pat.Patchable p (fun _ => mono _ _) (mono _ P) ξ) (keep)
    (L : Ω → Pat.Layer p (mono (Qt Γ i) (ResidueField W)) K α)
    (M : ∀ (a : Ω) (w : W →+* TruncatedWittQuotient p j (ResidueField W)), (∀ x, TruncatedWittQuotient.red p j _ (w x) = residue W x ^ p ^ e) →
      Nonempty (StageModel j κ G v lev a (la · · a) (single · 1) (mapRingHom _ (TruncatedWittQuotient.red p j _)) (TruncatedWittQuotient.monos p j _ _) (fun x => single 1 (w x))
        (fun t => single (QuotientGroup.mk (ν t ^ p ^ e)) (w (algebraMap ℤ_[p] W (S.flagWt _ t)))) (L a))) :
    ∃ (x : Pt (OO W) (S.Tor (N + 1)) (MonoidAlgebra (TruncatedWittQuotient p j P) (Qt Γ i))) (c : ℤ_[p] →+* MonoidAlgebra (TruncatedWittQuotient p j P) (Qt Γ i)),
      (∀ t, x (of _ t) = c (S.flagWt _ t) * TruncatedWittQuotient.monos p j P (Qt Γ i) (QuotientGroup.mk (ν t ^ p ^ e), 1)) ∧
      (∀ μ, mapRingHom _ (TruncatedWittQuotient.red p j P) (x μ) = mapRingHom _ a (proj (pw Γ i) (push _ ν μ)) ^ p ^ e) ∧
      Nonempty (Model j G (fun i => End.of (((ArtinAllFields.Pat.real κ).ch (.id (S.Tor (N + 1)))).Z .univ S fun g => co i g • of (OO W) (τ i g))) v (mapRingHom _ (TruncatedWittQuotient.red p j P))
        (TruncatedWittQuotient.monos p j P _) x (.pat pt keep L)) := by
  obtain ⟨ξ', w₀, w, r₀, r₁, hw, red, mon⟩ := exists_first_lift p j _ a φ ξ hφ hξ e
  have th := TruncatedWittQuotient.isThick_monos p j (ResidueField W) (Qt Γ i)
  let χ : S.Tor (N + 1) →* MonoidAlgebra (TruncatedWittQuotient p j (ResidueField W)) (Qt Γ i) :=
    ⟨⟨fun t => single (QuotientGroup.mk (ν t ^ p ^ e)) (w₀ (algebraMap ℤ_[p] W (S.flagWt _ t))), by simp [MonoidAlgebra.one_def]⟩, by simp [mul_pow]⟩
  have rχ (t) : mapRingHom _ (TruncatedWittQuotient.red p j _) (χ t) = single (QuotientGroup.mk (ν t ^ p ^ e)) 1 := by
    obtain ⟨c, k⟩ := S.dvd_flagWt t
    simp [χ, eq_add_of_sub_eq k]
  have sm : ∀ u ∈ pw (S.Tor (N + 1)) (i + j), χ u = 1 := by
    rintro _ ⟨t, rfl⟩
    have := dvd_sub_pow_of_dvd_sub ((th.ker (χ t ^ p ^ (i + 1) - 1)).1 (by
      rw [map_sub, map_pow, rχ, MonoidAlgebra.single_pow, ← QuotientGroup.mk_pow, (QuotientGroup.eq_one_iff _).2 (by exact ⟨_, rfl⟩), map_one, one_pow]
      exact sub_self _)) j
    rwa [pow_succ _ j, p_pow, zero_mul, zero_dvd_iff, sub_eq_zero, one_pow, ← pow_mul, ← pow_add, add_right_comm, ← map_pow] at this
  have su : Function.Surjective w₀ := fun y => by
    have k (n : ℕ) : ∃ b c, y = w₀ b + p ^ n * c := by
      induction n with
      | zero => exact ⟨0, y, by simp⟩
      | succ n ih =>
        obtain ⟨b, c, rfl⟩ := ih
        obtain ⟨u, hu⟩ := ((bijective_iterateFrobenius (ResidueField W) p e).2.comp residue_surjective) (TruncatedWittQuotient.red p j _ c)
        obtain ⟨z, hz⟩ := ((TruncatedWittQuotient.isThick p j _).ker (c - w₀ u)).1 (by rw [map_sub, r₀, ← hu]; exact sub_self _)
        exact ⟨b + p ^ n * u, z, by simp [eq_add_of_sub_eq hz]; ring⟩
    simpa [TruncatedWittQuotient.p_pow, eq_comm] using k j
  have sm' (u) (m : u ∈ pw (S.Tor (N + 1)) (i + j)) : (ξ' fun _ => χ u) = 1 := by rw [sm u m]; exact ξ'.map_one
  obtain ⟨x, (xw : ∀ a, _ = single 1 (w a)), (xχ : ∀ t, _ = ξ' fun _ => χ t)⟩ :=
    exists_pt ((algebraMap (TruncatedWittQuotient p j P) _).comp w) ((ξ'.comp (Pi.constRingHom Ω _)).toMonoidHom.comp χ) _ sm'
  let q (t) : Qt Γ i := QuotientGroup.mk (ν t ^ p ^ e)
  have xq (t) : mapRingHom _ (TruncatedWittQuotient.red p j P) (x (of _ t)) = ξ fun _ => single (q t) 1 := by rw [xχ, red, rχ]
  refine ⟨x, (algebraMap (TruncatedWittQuotient p j P) _).comp (w.comp ((ultraLimitHom W).comp ((Pi.constRingHom StageIndex₂ W).comp (algebraMap ℤ_[p] W)))), fun t => ?_, fun μ => ?_,
    first th.surj (TruncatedWittQuotient.isThick_monos ..) pt red mon L keep (w := (algebraMap (TruncatedWittQuotient p j (ResidueField W)) _).comp w₀)
      ((RingHom.finite_algebraMap.2 inferInstance).comp (.of_surjective _ su)) χ sm (fun b => isLetter_mono (lc b) (ct b)) ap
      (fun a => (M a w₀ r₀).some) x
      (fun f => (xw _).trans (hw 1 f).symm) xχ (fun d => of _ (Function.invFun q d))
      (fun b d g ne => by rw [xq, Function.invFun_eq (f := q) ⟨τ b g, (Set.mem_of_indicator_ne_zero ne :)⟩]) fun b g => by
        rw [Fintype.sum_eq_single (q (τ b g)) fun d ne => by rw [Set.indicator_of_notMem (by exact ne.symm), mul_zero],
          Set.indicator_of_mem (by exact rfl), Algebra.smul_def, mul_comm]
        simp only [map_mul, xq, Function.apply_invFun_apply]⟩
  · refine (xχ t).trans ((hw _ fun _ => _).trans ?_)
    simp [TruncatedWittQuotient.monos, mono]; rfl
  have := charP_of_injective_algebraMap' (A := MonoidAlgebra P (Qt Γ i)) (ZMod p) p
  let f := (mapRingHom (Qt Γ i) (TruncatedWittQuotient.red p j P)).comp x
  let g := (iterateFrobenius _ p e).comp ((mapRingHom (Qt Γ i) a).comp ((proj (pw Γ i)).comp (push (OO W) ν)).toRingHom)
  have eo (t) : f (of _ t) = g (of _ t) := by simp [f, g, xχ, red, rχ, hξ, iterateFrobenius_def, ← Pi.one_def]
  have z (u) (m : u ∈ pw (S.Tor (N + 1)) (i + j)) : f (of _ u) = 1 := by rw [RingHom.comp_apply, xχ, sm' u m, map_one]
  refine (apply_eq_sum f z μ).trans (.trans (Finset.sum_congr rfl fun k _ => congrArg₂ _ ?_ (eo _)) (apply_eq_sum g (fun u m => eo u ▸ z u m) μ).symm)
  simp [f, g, xw, r₁, iterateFrobenius_def]

end ArtinAllFields.SphereSpectrum.Lim
