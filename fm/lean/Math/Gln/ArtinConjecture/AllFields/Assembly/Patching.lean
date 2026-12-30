import Gln.ArtinConjecture.AllFields.Assembly.StagewiseNullDefs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.Assembly.Support.ResolutionHeight
import Gln.ArtinConjecture.AllFields.Assembly.GenericStalks
import Gln.ArtinConjecture.AllFields.PatchedComplexes.PatchedChains.BaseChange
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Stages.Supports
import Gln.ArtinConjecture.AllFields.Chains.Orbits
noncomputable section
open scoped Classical
namespace ArtinAllFields.Top
open CategoryTheory ArtinSoluble Iwasawa IsLocalRing Filter OperatorCalculus Pat
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {n : ℕ} {W Γ Y Z B : Type} [CommRing W] [IsCoef p W]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommRing Y] [CommRing Z]

theorem exists_params [CA.IsCNL Y] [CA.IsCNL Z] (hp : (p : Y) ∈ maximalIdeal Y) (int : ∀ y : Y, ∃ a : ℤ, y - a ∈ maximalIdeal Y)
    (π : Y →+* Z) [IsLocalHom π] (δ : Pt W Γ Z) [IsLocalHom δ] : ∃ (Δ : Type) (_ : CommGroup Δ) (_ : TopologicalSpace Δ) (_ : IsFiniteZpModule p Δ)
    (ι : Γ →ₜ* Δ) (x : Pt W Δ Z), x.pull ι = δ ∧ ∀ y, π y ∈ RingHom.range x.zp := by
  have hz : (p : Z) ∈ maximalIdeal Z := by simpa only [map_natCast] using map_nonunit π _ hp
  have : PComplete p Y := .of_mem _ hp
  have : PComplete p Z := .of_mem _ hz
  obtain ⟨s, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian (maximalIdeal Y))
  choose χ sm one using fun i => exists_char_padicInt (maximalIdeal Y) hp (b := g i + 1) (by
    rw [add_sub_cancel_right]; exact hg.le (Ideal.subset_span ⟨i, rfl⟩))
  obtain ⟨η, m, gen⟩ : ∃ η : (Fin s → Multiplicative ℤ_[p]) →* Yˣ, (∀ a, (η a : Y) - 1 ∈ maximalIdeal Y) ∧ ∀ i, ∃ a, η a = g i + 1 := by
    refine ⟨∏ i, (χ i).comp (Pi.evalMonoidHom _ i), fun a => ?_, fun i => ⟨Pi.mulSingle i (.ofAdd 1), ?_⟩⟩
    · simp only [← Ideal.Quotient.eq] at sm ⊢; simp [sm]
    · rw [MonoidHom.finset_prod_apply, Finset.prod_eq_single i] <;> simp +contextual [one]
  have s₁ : Pt.Small p η := ⟨_, inferInstance, hp, m⟩
  have aug {A G : Type} [CommRing A] [IsLocalRing A] [PComplete p A] [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] (a : G) :
      Iwasawa.of A a - 1 ∈ maximalIdeal _ := fun u => by simpa using u.map (aug A G)
  have m₀ (a) : (δ.chr a : Z) - 1 ∈ maximalIdeal Z := by have := map_nonunit δ _ (aug a); rwa [map_sub, map_one] at this
  have s₂ : Pt.Small p (δ.chr.coprod ((Units.map π.toMonoidHom).comp η)) := ⟨_, inferInstance, hz, fun a => by
    have k := map_nonunit π _ (m a.2)
    rw [map_sub] at k
    simpa using Ideal.mul_sub_mul_mem _ (m₀ a.1) k⟩
  have mx : (maximalIdeal _).map (Pt.ofChr (padicIntHom p Y) η) ≥ maximalIdeal Y := hg.ge.trans (Ideal.span_le.2 (by
    rintro _ ⟨i, rfl⟩
    obtain ⟨a, e⟩ := gen i
    simpa [Pt.ofChr_of _ s₁, e] using Ideal.mem_map_of_mem (Pt.ofChr (padicIntHom p Y) η) (aug a)))
  have : IsLocalHom (padicIntHom p Y) := ((local_hom_TFAE _).out 4 1).1 (by
    rwa [PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_natCast])
  have := (Gen.local_ofChr hp (padicIntHom p Y) m).1
  replace mx := le_antisymm mx (map_maximalIdeal_le _)
  have su : Function.Surjective (Pt.ofChr (padicIntHom p Y) η) := surjective_of_mk_map_comp_surjective (I := maximalIdeal _) _
    (haus := mx ▸ inferInstance) (Ideal.Quotient.mk_surjective.forall.2 fun y => (int y).elim fun a h =>
      ⟨a, (Ideal.Quotient.eq.2 (by rwa [map_intCast, ← mx])).symm⟩)
  refine ⟨Γ × (Fin s → Multiplicative ℤ_[p]), inferInstance, inferInstance, inferInstance, .inl _ _,
    Pt.ofChr (δ.comp (algebraMap W _)) (δ.chr.coprod ((Units.map π.toMonoidHom).comp η)), ?_, su.forall.2 fun μ => ⟨push _ (.inr _ _) μ, ?_⟩⟩
  · rw [Pt.ofChr_pull (h := s₂)]
    exact (congrArg _ (MonoidHom.coprod_comp_inl _ _)).trans (Pt.ofChr_chr δ ⟨_, inferInstance, hz, m₀⟩)
  · have k {Δ : Type} [CommGroup Δ] [TopologicalSpace Δ] (x : Pt ℤ_[p] (Γ × Δ) Z) (y : Pt ℤ_[p] Δ Y) (μ) (e : x.pull (.inr _ _) = y.map π) :
      x (push _ (.inr _ _) μ) = π (y μ) := RingHom.congr_fun e μ
    apply k
    have s₃ : Pt.Small p ((Units.map π.toMonoidHom).comp η) :=
      ⟨_, inferInstance, hz, fun a => by have k := map_nonunit π _ (m a); rwa [map_sub, map_one] at k⟩
    rw [Pt.ofCharacter_padicIntPoint, Pt.ofChr_pull (h := s₂), Pt.ofChr_map (h := s₁) (h' := s₃), padicIntHom_unique (π.comp _)]
    exact congrArg _ (MonoidHom.coprod_comp_inr _ _)

namespace PatchedChains
theorem null_pi {ι : Type} {A A' : ι → Type} [∀ i, CommRing (A i)] [∀ i, CommRing (A' i)] [IsNoetherianRing Y] (e : ∀ i, Y →+* A i) (I : Ideal Y)
    {φ : ∀ i, A i →+* A' i} (su : ∀ i, Function.Surjective (φ i)) (ker : ∀ i, RingHom.ker (φ i) = I.map (e i)) {x : (∀ i, A i) →+* Z}
    (le : ∀ a ∈ I, x (e · a) = 0) {𝒰 : Filter ι} (hx : ∀ a, (∀ᶠ i in 𝒰, a i = 0) → x a = 0) {X : ∀ i, OperatorCalculus.Cx (A i)}
    (_ : ∀ i n, Module.Projective (A i) ((X i).X n)) {f : ∀ i, X i ⟶ X i} {k} (h : ∀ᶠ i in 𝒰, RankAt (.id _) ((tens (φ i)).cx.map (f i)) k 0) :
    RankAt x (piMap f) k 0 := by
  let q : (∀ i, A i) →+* ∀ i, A' i := RingHom.pi fun i => (φ i).comp (Pi.evalRingHom A i)
  obtain ⟨y, hy⟩ : ∃ y : _ →+* Z, ∀ a, y (q a) = x a := ⟨_, q.liftOfSurjective_comp_apply (Function.Surjective.piMap su) ⟨x, fun a h => by
    obtain ⟨s, g, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian I)
    have (i : ι) : a i ∈ Ideal.span (.range (e i ∘ g)) := by rw [Set.range_comp, ← Ideal.map_span]; exact (ker i).le (congrFun h i)
    choose c hc using fun i => Ideal.mem_span_range_iff_exists_fun.1 (this i)
    rw [show a = ∑ j, (c · j) * (e · (g j)) by ext i; simp [← hc]]
    exact sum_mem fun j _ => Ideal.mul_mem_left _ _ (le _ (Ideal.subset_span ⟨j, rfl⟩))⟩⟩
  refine Descends.rankAt (φ := φ) (y := y) ⟨su, fun a => (hy a).symm, I.map (RingHom.pi e), Ideal.FG.map (IsNoetherian.noetherian I) _,
    Ideal.map_le_of_le_comap le, fun i => by rw [Ideal.map_map]; exact (ker i).le⟩ ?_
  obtain ⟨G, hG, h⟩ := h.exists_mem
  refine rankAt_piMap (u := q (1 - fun i => if i ∈ G then 0 else 1)) ?_ Submodule.fg_bot bot_le fun i ne => ?_
  · rw [hy, map_sub, map_one, hx _ (eventually_of_mem hG fun i h => if_pos h)]; simp
  · exact (h i (by_contra fun n => ne (by simp [q, n]))).of_ker (by simp) fun _ u => u.map (Ideal.Quotient.mk _)

theorem rankAt_eval_zero_of_homotopy {M : Type} [AddCommGroup M] [Module Z M] [Ch.DifferentialGrading M] (D : Ch.IsDifferentialGraded Z M) {t : Terms S B} {c : B → Z} {T : F.Prime → ℕ → Module.End Z M}
    (hT : ∀ a ∈ t, ∀ w ∈ a.2, Ch.IsHom 0 (T w.1 w.2)) {k : ℤ} (h : ∃ h : Module.End Z M, Ch.Deg 1 h ∧ ∀ y ∈ Ch.DifferentialGrading.X k,
      t.eval (fun b => algebraMap Z (Module.End Z M) (c b)) T y = Ch.d (h y) + h (Ch.d y)) :
    RankAt (.id Z) (t.eval (fun b => algebraMap Z (End D.cx) (c b)) fun w i => D.toHom D (T w i) : End _) (-k) 0 := by
  obtain ⟨h, dg, e⟩ := h
  refine ResolutionSupport.null_iff_rankAt_zero.1 ⟨D.entry D h _ _, D.entry D h _ _, fun y => D.val_injective ?_⟩
  rw [map_add, D.val_d (by omega), D.val_entry D dg (by omega), D.val_entry D dg rfl, D.val_d rfl, ← e _ (by simpa using D.val_mem y)]
  clear e
  induction t with
  | nil => rfl
  | cons a t ih =>
    rw [List.forall_mem_cons] at hT
    have : D.val _ (((a.2.map fun w => End.of (D.toHom D (T w.1 w.2))).prod.f _).hom y) = (a.2.map fun w => T w.1 w.2).prod (D.val _ y) := by
      replace hT := hT.1
      generalize a.2 = l at hT
      induction l with
      | nil => rfl
      | cons w l ih => rw [List.forall_mem_cons] at hT; exact (D.val_toHom D hT.1 _).trans (congrArg (T w.1 w.2) (ih hT.2))
    exact congrArg₂ (c a.1 • · + ·) this (ih hT.2)

theorem lift_algebraMap {φ : Y →+* Z} {X X'} (L : Lift φ X X') (a) : L.map (algebraMap Y _ a) = algebraMap Z _ (φ a) := by
  change L.e.inv ≫ L.C.cx.map (a • 𝟙 X) ≫ L.e.hom = φ a • 𝟙 X'
  simp [ResolutionSupport.coeff_complex_map_smul]

theorem null_back {φ : Y →+* Z} {X X'} (L : Lift φ X X') (e : L.C = tens φ) {t : Terms S B} {c : B → Y} {T T'} {k}
    (hT : ∀ a ∈ t, ∀ w ∈ a.2, L.map ((T : F.Prime → ℕ → End X) w.1.1 w.2) = (T' : F.Prime → ℕ → End X') w.1.1 w.2)
    (h : RankAt (.id Z) (t.eval (A := End X') (fun b => algebraMap Z _ (φ (c b))) T') k 0) :
    RankAt (.id Z) ((tens φ).cx.map (t.eval (A := End X) (fun b => algebraMap Y _ (c b)) T)) k 0 := by
  rw [← t.map_eval L.map (fun _ => lift_algebraMap L _) hT] at h
  generalize t.eval (A := End X) _ T = f at h
  have : RankAt (.id Z) (L.e.hom ≫ (L.e.inv ≫ L.C.cx.map f ≫ L.e.hom) ≫ L.e.inv) k 0 := (h.postcomp _).precomp _
  rw [← e]; simpa using this

section
variable {K : Type} [Field K] [NumberField K] [Algebra ℤ_[p] Y] [Algebra ℤ_[p] Z] (X : Cx.Side p K) {V} {δ : Fin (n + 1) → (Cx.Af K)ˣ →* Yˣ} {A}
  (ch : Cx.IsChar p V δ) (hA : X.IsSupp V A)
include ch hA

theorem projective (k) : Module.Projective Y ((ordinaryComplex X V δ A).X k) := by
  have pr : Module.Projective Y (X.ord V δ A Y).Ch := X.valid_sys.projective fun s _ => have := (X.free_stalk ch hA hA s).1; .of_free
  have main {M : Type} [AddCommGroup M] [Module Y M] [Ch.DifferentialGrading M] (D : Ch.IsDifferentialGraded Y M) (_ : Module.Projective Y M) : Module.Projective Y (D.cx.X k) :=
    let T (i : ℤ) : Submodule Y M := { Ch.DifferentialGrading.X (M := M) i with smul_mem' := fun r _ => D.smul_mem r }
    Module.Projective.directSum_iff.1 (.of_equiv (LinearEquiv.ofBijective (DirectSum.coeLinearMap T) D.internal).symm) (-k)
  exact main _ pr

theorem null_stage (ag : Agree (n + 1) A .univ) (φ : Y →+* Z) {t : Terms S B} {v : F.Prime → _} (off : ∀ a ∈ t, ∀ w ∈ a.2, v w.1 ∉ V) {c : B → Y} {k}
    (h : IsNullOnChains (X.ord V (fun i => (Units.map φ.toMonoidHom).comp (δ i)) .univ Z) v t (fun b => φ (c b)) k) :
    RankAt (.id Z) ((tens φ).cx.map (t.eval (fun b => algebraMap Y (End (ordinaryComplex X V δ A)) (c b)) fun w => ordinaryHeckeOperator X V δ A (v w) : End _)) (-k) 0 := by
  obtain ⟨L, e, -, hL⟩ := Ex.exists_ordLift (φ := φ) X ch (δ' := fun i => (Units.map φ.toMonoidHom).comp (δ i)) (fun _ _ => rfl) hA
  rw [← sys_congr (fun _ _ => rfl) ag] at h
  have nl := rankAt_eval_zero_of_homotopy (isDG_ordinaryChains X V (fun i => (Units.map φ.toMonoidHom).comp (δ i)) A) (t := t) (c := fun b => φ (c b))
    (T := fun w i => Cx.hecke (v w) i _) (fun a ha w hw => (X.isMap_hecke ch.lev (off a ha w hw) hA _).isHom X.valid_sys X.valid_sys) h
  exact null_back L e (T' := fun w => ordinaryHeckeOperator X V _ A (v w)) (fun a ha w hw => hL _ (off a ha w hw) _) nl
end

variable (W Γ) in
def down (j : ℕ) : Iwasawa ℤ_[p] Γ →+* StageRing W Γ j := (red W Γ j).comp (mapCoeff Γ (padicIntHom p W))

theorem lim_down (μ) : lim W Γ (fun i => down W Γ i.1 μ) = mapCoeff Γ (padicIntHom p (OO W)) μ :=
  (lim_red W Γ fun _ => mapCoeff Γ (padicIntHom p W) μ).trans <| ext_coeff fun U g => by
    rw [coeff_limitIwasawa]
    have k (a) : ultraLimitHom W (fun _ => padicIntHom p W a) = padicIntHom p _ a := map_padicIntHom₂ ((ultraLimitHom W).comp (Pi.constRingHom StageIndex₂ W)) a
    simp [proj_mapCoeff, k]

theorem finite_down (j) : (Set.range (down W Γ j)).Finite := by
  refine (Set.finite_range fun f : Qt Γ j → Fin (p ^ (j + 1)) => (MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm fun g =>
    ((f g : ℕ) : W ⧸ Ideal.span {(p : W) ^ (j + 1)})) : MonoidAlgebra _ _)).subset ?_
  rintro _ ⟨μ, rfl⟩
  refine ⟨fun g => ⟨_, ((proj (pw Γ j) μ).coeff g).appr_lt _⟩, ?_⟩
  have k (a : ℤ_[p]) : Ideal.Quotient.mk (Ideal.span {(p : W) ^ (j + 1)}) (padicIntHom p W a) = a.appr (j + 1) :=
    Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (by simpa using map_dvd (padicIntHom p W) (Ideal.mem_span_singleton.1 (a.appr_spec (j + 1)))))
  change @Eq (MonoidAlgebra _ _) _ (MonoidAlgebra.mapRingHom _ (Ideal.Quotient.mk _) (proj (pw Γ j) (mapCoeff Γ (padicIntHom p W) μ)))
  ext g; simp [proj_mapCoeff, k]

theorem patchedMap_eval {ι : Type} {A : ι → Type} [∀ i, CommRing (A i)] (x : (∀ i, A i) →+* Z) (X : ∀ i, OperatorCalculus.Cx (A i)) (t : Terms S B)
    (c : B → ∀ i, A i) (h : F.Prime → ℕ → ∀ i, End (X i)) : patchedMap x (fun i => (t.eval (fun b => algebraMap _ (End (X i)) (c b i)) (h · · i) : End _)) =
      t.eval (fun b => algebraMap Z (End (pat x X)) (x (c b))) fun w k => patchedMap x (h w k) := by
  let P : (∀ i, End (X i)) →+* End (pat x X) := ⟨⟨⟨patchedMap x, patchedMap_id⟩, fun f g => patchedMap_comp₂ g f⟩, patchedMap_zero, patchedMap_add⟩
  refine Eq.trans (congrArg P (funext fun i => ?_)) (t.map_eval P (c := fun b i => algebraMap _ _ (c b i)) (h := h)
    (fun b => (patchedMap_smul (c b) fun i => 𝟙 (X i)).trans (congrArg _ patchedMap_id)) fun _ _ _ _ => rfl)
  exact (t.map_eval (Pi.evalRingHom (fun i => End (X i)) i) (c := fun b i => algebraMap _ _ (c b i)) (h := h) (fun _ => rfl) fun _ _ _ _ => rfl).symm
end PatchedChains
open PatchedChains

theorem IsNullAtAlmostAllStages.killedAt [Algebra ℤ_[p] W] (κ : KroneckerClassFamily E W) {ι : S.Tor (n + 1) →ₜ* Γ} {x : Pt (OO W) Γ Z} {ρ : Pt ℤ_[p] Γ Y}
    (su : Function.Surjective ρ) {f : Y →+* Z} (eq : ∀ μ, x.zp μ = f (ρ μ)) {t : Terms S B} {c : B → Y} {k}
    (h : IsNullAtAlmostAllStages (ρ.chr.comp ι.toMonoidHom) t c k) {Γ₁ : Type} [CommGroup Γ₁] [TopologicalSpace Γ₁] [IsFiniteZpModule p Γ₁]
    (δ₁ : S.Tor (n + 1) →ₜ* Γ₁) (ι₁ : Γ₁ →ₜ* Γ) (hι : ι₁.comp δ₁ = ι) : ∃ (X : OperatorCalculus.Cx Z) (L : Lift (x.pull ι₁) (((real κ).ch δ₁).Y .univ) X),
      RankAt (.id Z) (t.eval (fun b => algebraMap Z (End X) (f (c b))) fun w i => L.map (((real κ).ch δ₁).hecke .univ w i) : End X) (-k) 0 := by
  obtain ⟨c, rfl⟩ := su.comp_left c
  have (j : ℕ) : ∃ (Λ : Type) (_ : CommRing Λ) (φ : StageRing W Γ j →+* Λ), Function.Surjective φ ∧ RingHom.ker φ = (RingHom.ker ρ).map (down W Γ j) :=
    ⟨_, _, _, Ideal.Quotient.mk_surjective, Ideal.mk_ker⟩
  choose Λ _ φ s ker using this
  have nl := null_pi (ι := StageIndex₂) (down W Γ ·.1) (RingHom.ker ρ) (φ := (φ ·.1)) (s ·.1) (ker ·.1) (x := x.comp (lim W Γ))
    (fun μ h => by rw [RingHom.comp_apply, lim_down]; exact (eq μ).trans (by rw [h, map_zero])) (𝒰 := StageUltrafilter₃)
    (fun a h => by
      obtain ⟨_, _, -, k⟩ := (isLim W Γ).ker
      rw [RingHom.comp_apply, (k a).2 fun _ => h.mono fun _ e => e ▸ zero_mem _, map_zero])
    (X := stY W ι .univ) (fun i => projective _ (isChar W ι i) (isSupp_supp _ _)) (k := -k)
    (f := fun i => (t.eval (fun b => algebraMap _ (End (stY W ι .univ i)) (down W Γ i.1 (c b))) (stT W ι .univ · · i) : End _))
    (eventually_stageUltrafilter_iff.2 (.of_forall fun j => ?_))
  · have nl := (tens (lim W Γ)).rankAt nl
    change RankAt x (patchedMap _ _) _ _ at nl
    rw [patchedMap_eval (lim W Γ) (stY W ι .univ) t (fun b i => down W Γ i.1 (c b)) (stT W ι .univ)] at nl
    have ext := real_ext κ δ₁ .univ ι₁
    rw [hι] at ext
    obtain ⟨L, -, hL⟩ := ext
    obtain ⟨X, ⟨M⟩⟩ : ∃ X, Nonempty (Lift x (pat (lim W Γ) (stY W ι .univ)) X) := ⟨_, ⟨(tens x).lift _⟩⟩
    obtain ⟨N, hN⟩ := L.exists_comp M
    have nl := M.rankAt (x := .id Z) nl
    rw [t.map_eval M.map (c' := fun b => algebraMap Z _ (f (ρ (c b)))) (fun b => by rw [lift_algebraMap, lim_down, ← eq]; rfl)
      (h' := fun w i => N.map (((real κ).ch δ₁).hecke .univ w i)) fun _ _ w _ => by
        have := hL _ w.1.2 w.2
        rw [Fld.prime_place] at this
        exact ((hN _).trans (congrArg M.map this)).symm] at nl
    exact ⟨X, N, nl⟩
  have : Algebra ℤ_[p] (Λ j) := ((φ j).comp (algebraMap _ _)).toAlgebra
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Y →+* Λ j, ∀ μ, ψ (ρ μ) = φ j (down W Γ j μ) :=
    ⟨_, RingHom.liftOfSurjective_comp_apply ρ su ⟨(φ j).comp (down W Γ j), fun μ h => (ker j).ge (Ideal.mem_map_of_mem _ h)⟩⟩
  have val (a) : ψ ((ρ.chr.comp ι.toMonoidHom) a) = φ j (StageRing.of W (ι a : Qt Γ j)) :=
    (hψ (Iwasawa.of _ (ι a))).trans (by rw [PatchedChains.down, RingHom.comp_apply, mapCoeff_of, red_of])
  have st := h (Λ j) ψ (j + 1) (((finite_down j).image (φ j)).subset (Set.range_subset_iff.2 (su.forall.2 fun μ => ⟨_, ⟨μ, rfl⟩, (hψ μ).symm⟩)))
    (fun a => by
      have : (ι a : Qt Γ j) ^ p ^ (j + 1) = 1 := (QuotientGroup.eq_one_iff (ι a ^ _)).2 ⟨_, rfl⟩
      rw [val, ← map_pow, ← Units.val_pow_eq_pow_val, ← map_pow, this]; simp)
    (fun i m => (Units.map (φ j).toMonoidHom).comp (chr W ι (j, m) i))
    (fun m => have c := isChar W ι (j, m); { lev := c.lev, nil := by simpa using c.nil.map (φ j), smooth := fun i => (c.smooth i).comp (Units.map (φ j).toMonoidHom) })
    fun i y => ((isCharacter_toFiniteTorus S j).lim y).mono fun m e => by
      rw [val]; exact congrArg (fun a => φ j (StageRing.of W (Qt.map j (ι.comp (S.emb i)) a))) e
  filter_upwards [st, mem_supp (S := S) (N := n + 1) (𝒮 := .univ) fun _ _ _ _ => trivial,
    (List.finite_toSet t).eventually_all.2 fun a _ => a.2.finite_toSet.eventually_all.2 fun w _ => S.mem_st w.1] with m st ag off
  simp only [Function.comp_apply, hψ] at st
  exact null_stage _ (isChar W ι (j, m)) (isSupp_supp _ _) ag (φ j) (v := (·.st m)) (fun a ha w hw h => w.1.2 (S.mem_primes.1 ((off a ha w hw).1 h))) st

theorem IsNullAtAlmostAllStages.killed [Algebra ℤ_[p] W] (κ : KroneckerClassFamily E W) {ι : S.Tor (n + 1) →ₜ* Γ} {x : Pt (OO W) Γ Z} {ρ : Pt ℤ_[p] Γ Y}
    (su : Function.Surjective ρ) {f : Y →+* Z} (eq : ∀ μ, x.zp μ = f (ρ μ)) {t : Terms S B} {c : B → Y} {k}
    (h : IsNullAtAlmostAllStages (ρ.chr.comp ι.toMonoidHom) t c k) : Killed (real κ) (x.pull ι) t (fun b => f (c b)) k := by
  obtain ⟨X, N, nl⟩ := h.killedAt κ su eq (.id _) ι rfl
  obtain ⟨a, b, e⟩ := ResolutionSupport.null_iff_rankAt_zero.2 nl
  exact ⟨X, N, ModuleCat.ofHom a, ModuleCat.ofHom b, ModuleCat.hom_ext (LinearMap.ext e)⟩
end ArtinAllFields.Top
