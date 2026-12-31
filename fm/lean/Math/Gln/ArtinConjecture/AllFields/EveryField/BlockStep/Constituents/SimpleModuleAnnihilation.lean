import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.Constituents.FiniteCohomology
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.Constituents.FiniteCoverPoint
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.ConstantLetters
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ConstituentModules
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.FaceDefs
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.LinkedModules.RigidFaces.MassesMeasures
noncomputable section
namespace ArtinAllFields.EF.BlockStep₂.FiniteCoverBranch
open CategoryTheory Limits
open RankInduction₂.Purity₃ (GeometricPointModule Pol ev kerOf SubKer)
open RankInduction₂.Purity₃.ModuleAnnihilators (evA ev_single ev_alg)
open Sh.OperatorProjectors (hAlg)
variable {R L L' O B 𝔅 : Type} [CommRing R] [CommRing O] [Ring 𝔅] [Algebra O 𝔅] {M : GeometricPointModule R L}

theorem ev_eq (g : R →+* O) (v : L → 𝔅) (Q : Pol R L) : ev g v Q = evalWords g v Q.coeff := by
  conv_lhs => rw [← Q.sum_coeff_single, map_finsuppSum]
  simp only [ev_single, FreeMonoid.lift_apply]; rfl

theorem move (s : M.Simple) {v : M.V} (n : v ≠ 0) (w) : ∃ F, evA M.k M.ρ F v = w :=
  (Module.Projective.exists_dual_eq_one M.k n).elim fun ℓ e => (RankInduction₂.Purity₃.ModuleAnnihilators.surj s (ℓ.smulRight w)).imp fun F k => by simp [k, e]

theorem exists_fix (s : M.Simple) {Y Z : ArtinAllFields.OperatorCalculus.Cx M.k} {r : Y ⟶ Z} {op : L → End Y} (no : ¬ SubKer r op M.ρ) (fin : HasFiniteTotalHomology (kernel r)) (car : ∀ l, ∃ o, op l ≫ r = r ≫ o)
    {x : M.V} (ne : x ≠ 0) : ∃ F, evA M.k M.ρ F x = x ∧ ∀ G a b, G = a * F * b → ∀ k v, (r.f k).hom v = 0 → (Y.d k (k + 1)).hom v = 0 →
      ∃ u, (r.f _).hom u = 0 ∧ (Y.d (k - 1) k).hom u = ((evA M.k op G).f k).hom v := by
  have ex (l) : ∃ o : End (kernel r), o ≫ kernel.ι r = kernel.ι r ≫ op l := (car l).elim fun o e => ⟨_, kernel.lift_ι r _ (by simp [e])⟩
  choose o ho using ex
  replace no : ¬ RankInduction₂.Purity₃.Sub _ o M.ρ := fun h => no ⟨o, ho, h⟩
  have inj (k) : Function.Injective ((kernel.ι r).f k).hom := (ModuleCat.mono_iff_injective _).1 inferInstance
  have ex (k) : Function.Exact ((kernel.ι r).f k).hom (r.f k).hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 ((ShortComplex.exact_kernel r).map (HomologicalComplex.eval _ _ k))
  generalize kernel.ι r = ι at ho inj ex
  generalize kernel r = K at *
  obtain ⟨F, e, z⟩ : ∃ F, evA M.k M.ρ F x = x ∧ ∀ j ∈ degs K, hAlg j K (evA M.k o F) = 0 := by
    refine Set.Finite.induction_on (degs K) fin.2 ⟨1, by rw [map_one]; rfl, nofun⟩ fun {j _} _ _ ⟨F, e, z⟩ => by_contra fun n => ?_
    refine no (RankInduction₂.Purity₃.ModuleAnnihilators.sub_of s j (fin.1 j) fun G h => (congrArg _ (LinearMap.ext fun u => by_contra fun c => n ?_)).trans (LinearMap.map_zero _))
    obtain ⟨⟨a, ha⟩, b, hb⟩ := And.intro (move s c x) (move s ne u)
    refine ⟨a * G * b * F, by simp only [map_mul, Module.End.mul_apply, e, hb, ha], Set.forall_mem_insert.2 ⟨?_, fun i m => ?_⟩⟩
    · simp only [map_mul, h, mul_zero, zero_mul]
    · simp only [map_mul, z i m, mul_zero]
  refine ⟨F, e, fun G a b eq k v h c => ?_⟩
  replace z : hAlg k K (evA M.k o F) = 0 := (em (Subsingleton (K.homology k))).elim (fun _ => Subsingleton.elim ..) (z k)
  replace z : hAlg k K (evA M.k o G) = 0 := by simp only [eq, map_mul, z, mul_zero, zero_mul]
  obtain ⟨v, rfl⟩ := (ex k v).1 h
  obtain ⟨u, d⟩ := RankInduction₂.Purity₃.ModuleAnnihilators.kills_iff.1 (ModuleCat.hom_ext z) v (inj _ ((congr($(ι.comm k (k + 1)).hom v).symm.trans c).trans (map_zero _).symm))
  have sq (G) : evA M.k o G ≫ ι = ι ≫ evA M.k op G := by
    induction G using MonoidAlgebra.induction_on with
    | of w =>
      induction w using FreeMonoid.inductionOn with
      | one => simp only [map_one]; rfl
      | of l => simpa only [MonoidAlgebra.of_apply, RankInduction₂.Purity₃.ModuleAnnihilators.evalAlgHom_single_of] using ho l
      | mul _ _ s t => simp only [map_mul]; rw [End.mul_def, End.mul_def, Category.assoc, s, reassoc_of% t]
    | add _ _ s t => rw [map_add, map_add]; exact (Preadditive.add_comp ..).trans ((congrArg₂ (· + ·) s t).trans (Preadditive.comp_add ..).symm)
    | smul c _ s => rw [map_smul, map_smul]; exact (Linear.smul_comp ..).trans ((congrArg (c • ·) s).trans (Linear.comp_smul ..).symm)
  exact ⟨(ι.f _).hom u, (ex _ _).2 ⟨u, rfl⟩, (congr($(ι.comm (k - 1) k).hom u).trans (congrArg (ι.f k).hom d)).trans congr(($(sq G).f k).hom v)⟩

theorem nil_of {Y : ArtinAllFields.OperatorCalculus.Cx M.k} {op : L → End Y} (h : RankInduction₂.Purity₃.Sub Y op M.ρ) {z G} {w : End Y} (e : w = evA M.k op G)
    (nil : ∀ k, IsNilpotent (HomologicalComplex.homologyMap (evA M.k op z * w : End _) k).hom) {v} (fix : evA M.k M.ρ (z * G) v = v) : v = 0 := by
  obtain ⟨j, h⟩ := RankInduction₂.Purity₃.ModuleAnnihilators.of_sub (M := M.on (.id M.k) M.ρ) h
  have q (a : End Y) : (HomologicalComplex.homologyMap a j).hom = hAlg j Y a := rfl
  obtain ⟨m, nil⟩ := nil j
  rw [q, e, ← map_mul (evA M.k op), ← map_pow (hAlg j Y), ← map_pow (evA M.k op)] at nil
  have : evA M.k M.ρ ((z * G) ^ m) = 0 := by generalize (z * G) ^ m = Q at nil; exact h Q nil
  rw [← Function.iterate_fixed fix m, ← Module.End.pow_apply, ← map_pow, this]; rfl

variable {p n N : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {W : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W] {C : Ctx F W} {𝔯 : Rings p W} (P : Step C 𝔯 n N)

theorem kills (s : M.Simple) (x : 𝔯.Λ →+* M.k) (disc : x (𝔯.x P.y.disc) ≠ 0) {T : L → C.D.Ops (n + 1) C.S 𝔯.R} (sub : RankInduction₂.Purity₃.Sub (P.cx x ⊥) (fun l => P.op x ⊥ (T l)) M.ρ)
    (no : ∀ b le, ¬ SubKer (P.res x (C.D.faces n 1 C.S {b}) (C.D.faces n 1 C.S ∅) le) (fun l => P.op x _ (T l)) M.ρ) {z}
    (d : P.Drops x (evA M.k (fun l => P.op x ⊥ (T l)) z)) : evA M.k M.ρ z = 0 := LinearMap.ext fun v => by_contra fun ne => by
  have car {𝔈 𝔈'} (le T) : P.op x _ T ≫ P.res x (C.D.faces n 1 C.S 𝔈) (C.D.faces n 1 C.S 𝔈') le = P.res x _ _ le ≫ P.op x _ T :=
    congr_app (Sh.patchRes_op _ _ _ _ _ le (fun _ => ⟨C.D.X.isSupp_allow (C.D.isLev _ _), C.D.X.isSupp_allow (C.D.isLev _ _)⟩) T) P.π
  choose F fix k using fun b => exists_fix s (no b (C.D.faces_mono (Set.empty_subset _))) (fin_end P x disc b _) (fun l => ⟨_, car _ _⟩) (ne_zero_of_map ne)
  obtain ⟨G, e⟩ := move s ne v
  obtain ⟨w, hw⟩ := ConstantLetters.exists_lin (.id M.k) T (F false * F true * G).coeff
  have eq (𝒜 : ℕ → _) (su : ∀ m, C.D.X.IsSupp (C.D.lev C.S m) (𝒜 m)) : evalLetters id (P.op x 𝒜) w = evA M.k (fun l => P.op x 𝒜 (T l)) (F false * F true * G) :=
    (hw ⟨⟨P.op x 𝒜, congr_app (Sh.patchOp_one _ _ _ _ _ su) _⟩, fun _ _ => congr_app (Sh.patchOp_mul ..) _⟩).trans (ev_eq ..).symm
  refine ne (nil_of sub (eq ⊥ fun _ _ h => h.elim) (d w fun b le => ?_) (by simp only [map_mul, Module.End.mul_apply, e, fix]))
  rw [eq (C.D.faces n 1 C.S {b}) fun _ => C.D.X.isSupp_allow (C.D.isLev _ _)]
  exact k b _ (bif b then F false else 1) (bif b then G else F true * G) (by cases b <;> simp only [cond, one_mul, mul_assoc])

theorem names {Λ k : Type} [CommRing Λ] [CommRing k] [Ring B] [Algebra k B] {S : F.Lev} (φ : R →+* Λ) (x : Λ →+* k) (f : Λ →+* O) (op : L → B) (v : L → 𝔅) (K : Name S → B)
    (add : ∀ T m l l', K ⟨T, m, l + l'⟩ = K ⟨T, m, l⟩ + K ⟨T, m, l'⟩) (ℓ : ∀ T, IsDeepModulus S T → OpenSubgroup T.LevelClassGroup → T.LevelClassGroup → L)
    (mass : ∀ T m U g l, IsCoset U g l → op (ℓ T m U g) = K ⟨T, m, l⟩) (le : kerOf (x.comp φ) op ≤ kerOf (f.comp φ) v) : ∃ w : Name S → 𝔅,
    (∀ T m l l', w ⟨T, m, l + l'⟩ = w ⟨T, m, l⟩ + w ⟨T, m, l'⟩) ∧ (∀ T m U g l, IsCoset U g l → v (ℓ T m U g) = w ⟨T, m, l⟩) ∧ ∀ z, ∃ Q, ev x op Q = evalWords x K z ∧ ev f v Q = evalWords f w z := by
  let N := (ev (x.comp φ) op).range.toAddSubgroup
  have ex (ν) : ∃ Q, ev (x.comp φ) op Q = K ν := (QuotientAddGroup.eq_zero_iff (N := N) _).1 <|
    Rat.LinkedModules.RigidFaces.ext_mass (b := 0) (a := (QuotientAddGroup.mk' N).comp (.mk' (fun l => K ⟨ν.T, ν.mdl, l⟩) (add _ _)))
      (fun U g l h => (QuotientAddGroup.eq_zero_iff (N := N) _).2 ⟨.single (.of (ℓ _ ν.mdl U g)) 1, by simpa [ev_single] using mass _ ν.mdl U g l h⟩) ν.l
  choose Q e using ex
  have k (a b) (h : ev (x.comp φ) op a = ev (x.comp φ) op b) := (RingHom.sub_mem_ker_iff _).1 (le ((RingHom.sub_mem_ker_iff _).2 h))
  have s {O 𝔅 : Type} [CommRing O] [Ring 𝔅] [Algebra O 𝔅] (f : Λ →+* O) (v : L → 𝔅) (z : _ →₀ Λ) :=
    Dv.ringHom_map_evp (fun ν => MonoidAlgebra.mapRingHom _ φ (Q ν)) z (ev f v) id f (ev_alg f v)
  simp only [ev_comp] at s
  refine ⟨fun ν => ev (f.comp φ) v (Q ν), fun T m l l' => (k _ _ ?_).trans (RingHom.map_add ..), fun T m U g l h => ?_, fun z => ⟨_, (s x op z).trans (by simp only [e]), s f v z⟩⟩
  · rw [RingHom.map_add, e, e, e, add]
  · simpa [ev_single, e, mass T m U g l h] using k (.single (.of (ℓ T m U g)) 1) (Q ⟨T, m, l⟩)

theorem bridge [IsLocalRing R] {φ : R →+* 𝔯.Λ} (fin : φ.Finite) (flat : φ.Flat) (M : GeometricPointModule R L) (s : M.Simple) (ρ : L' → Module.End M.k M.V) (T : L ⊕ L' → C.D.Ops (n + 1) C.S 𝔯.R)
    (H : ∀ x : 𝔯.Λ →+* M.k, x.comp φ = M.g → x (𝔯.x P.y.disc) ≠ 0 → RankInduction₂.Purity₃.Sub (P.cx x ⊥) (fun l => P.op x ⊥ (T l)) (Sum.elim M.ρ ρ) ∧
      ∀ b le, ¬ SubKer (P.res x (C.D.faces n 1 C.S {b}) (C.D.faces n 1 C.S ∅) le) (fun l => P.op x _ (T l)) (Sum.elim M.ρ ρ))
    (ℓ : ∀ T, IsDeepModulus C.S T → OpenSubgroup T.LevelClassGroup → T.LevelClassGroup → L)
    (mass : ∀ (x : 𝔯.Λ →+* M.k) S m U g l, IsCoset U g l → P.op x ⊥ (T (.inl (ℓ S m U g))) = P.op x ⊥ (C.katz 𝔯 _ fun g => (l g : 𝔯.Λ)))
    {f : 𝔯.Λ →+* O} (disc : f (𝔯.x P.y.disc) ≠ 0) {v : L → 𝔅} (le : M.ker ≤ kerOf (f.comp φ) v) {𝒮 : Submonoid 𝔅} (z : 0 ∉ 𝒮) (sc : ∀ c ≠ 0, algebraMap O 𝔅 c ∈ 𝒮) :
    ∃ (x : 𝔯.Λ →+* M.k) (w : Name C.S → 𝔅), x.comp φ = M.g ∧ RingHom.ker x ≤ RingHom.ker f ∧ (∀ T m l l', w ⟨T, m, l + l'⟩ = w ⟨T, m, l⟩ + w ⟨T, m, l'⟩) ∧
      (∀ T m U g l, IsCoset U g l → v (ℓ T m U g) = w ⟨T, m, l⟩) ∧ ∀ s ∈ 𝒮, s ∉ Submodule.span O (evalWords f w '' P.dropping x) := by
  obtain ⟨x, ov, br⟩ := exists_branch fin flat le z
  have under : RingHom.ker x ≤ RingHom.ker f := fun a (h : x a = 0) => by_contra fun n =>
    br _ (sc (f a) n) (Submodule.subset_span ⟨_, (ev_alg x M.ρ a).trans (by rw [h, map_zero]), ev_alg f v a⟩)
  replace disc : x (𝔯.x P.y.disc) ≠ 0 := fun z => disc (under z)
  obtain ⟨sub, no⟩ := H x ov disc
  have k (Q : Pol 𝔯.Λ L) (d : P.Drops x (ev x (fun l => P.op x ⊥ (T (.inl l))) Q)) : ev x M.ρ Q = 0 := by
    obtain ⟨z, e⟩ : ∃ z, ∀ {B : Type} [Ring B] [Algebra M.k B] (v : L ⊕ L' → B), evA M.k v z = ev x (fun l => v (.inl l)) Q :=
      ⟨evalWords x (fun l => .single (.of (.inl l)) 1) Q.coeff, fun v => (ConstantLetters.algHom_map_evp (evA M.k v) ..).trans (by simp only [RankInduction₂.Purity₃.ModuleAnnihilators.evalAlgHom_single_of, ev_eq])⟩
    exact (e (Sum.elim M.ρ ρ)).symm.trans <| kills (M := ⟨M.k, M.V, M.g, Sum.elim M.ρ ρ⟩) P
      (top_unique (Eq.trans_le (Eq.symm s) (Algebra.adjoin_mono fun _ ⟨l, e⟩ => ⟨.inl l, e⟩))) x disc sub no ((congrArg (P.Drops x) (e fun l => P.op x ⊥ (T l))).mpr d)
  have zero (Y : ArtinAllFields.OperatorCalculus.Cx M.k) (z w : End Y) (h : z = 0) (k) : IsNilpotent (HomologicalComplex.homologyMap (z * w : End _) k).hom := by
    rw [h, zero_mul]; exact IsNilpotent.zero.map (hAlg k Y)
  obtain ⟨w, add, mass, h⟩ := names φ x f (fun l => P.op x ⊥ (T (.inl l))) v (fun ν : Name C.S => P.op x ⊥ (C.katz 𝔯 _ fun g => (ν.l g : 𝔯.Λ))) (fun T m l l' => by
    have := C.katz_linear (𝔯 := 𝔯) (N := n + 1) m.le (Dv.letter_int l).1 (Dv.letter_int l').1 1
    simp only [map_one, Pi.one_apply, one_smul, Pi.add_def, ← Int.cast_add] at this
    exact congr_app ((this.blockOperator_congr x (up P.B) P.y ⊥).trans (Sh.patchOp_add (T := C.katz 𝔯 _ _) (T' := C.katz 𝔯 _ _) ..)) P.π) ℓ (mass x) fun Q h => le <| by
      have := k _ fun _ _ => zero _ _ _ ((ev_comp φ x _ Q).trans h)
      rwa [ev_comp, ov] at this
  refine ⟨x, w, ov, under, add, mass, fun s a m => br s a (SetLike.le_def.1 (Submodule.span_le.2 ?_) m)⟩
  rintro _ ⟨z, d, rfl⟩
  obtain ⟨Q, e⟩ := h z
  exact Submodule.subset_span ⟨Q, k Q ((congrArg (P.Drops x) e.1).mpr d), e.2⟩

end ArtinAllFields.EF.BlockStep₂.FiniteCoverBranch
