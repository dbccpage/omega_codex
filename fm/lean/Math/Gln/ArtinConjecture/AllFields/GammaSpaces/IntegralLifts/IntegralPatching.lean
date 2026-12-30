import Gln.ArtinConjecture.AllFields.GammaSpaces.IntegralLifts.IntegralModel
import Gln.ArtinConjecture.AllFields.SphereSpectrum.Patching.DerivedTensor
open CategoryTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ArtinAllFields.GammaSpaceModel
open Ch ArtinAllFields.SphereSpectrum
open SphereSpectrum.Pat
namespace IntegralLifts
variable {p m j : ℕ} {J : Type} [SmallCategory J]

section
variable {B : Type} [CommGroup B] (Y : Cx m (J × SingleObj B))

def withZeroScalarMap {c c' : J} (φ : c ⟶ c') : WithZero B → (Y.M (c, .star _) →+ Y.M (c', .star _))
  | 0 => 0
  | (b : B) => Y.map (i := (c, .star _)) (j := (c', .star _)) (φ, b)

theorem isHom_zeroExtensionMap {c c' : J} (φ : c ⟶ c') : ∀ b, IsHom 0 (withZeroScalarMap Y φ b)
  | 0 => ⟨fun _ _ _ => zero_mem _, fun _ => map_zero d⟩
  | (_ : B) => Y.isHom _

theorem zeroExtensionMap_comp {c c' c'' : J} (φ : c ⟶ c') (ψ : c' ⟶ c'') (x) : ∀ a b, withZeroScalarMap Y (φ ≫ ψ) (b * a) x = withZeroScalarMap Y ψ b (withZeroScalarMap Y φ a x)
  | 0, b => by rw [mul_zero]; exact (withZeroScalarMap Y ψ b).map_zero.symm
  | _, 0 => by rw [zero_mul]; rfl
  | (a : B), (b : B) => Y.map_comp (i := (c, .star _)) (j := (c', .star _)) (k := (c'', .star _)) (φ, a) (ψ, b) x

abbrev withZeroComplex : Cx m (J × SingleObj (WithZero B)) where
  M c := Y.M (c.1, .star _)
  isDG _ := Y.isDG _
  map φ := withZeroScalarMap Y φ.1 φ.2
  isHom _ := isHom_zeroExtensionMap Y _ _
  map_id c := Y.map_id (c.1, .star _)
  map_comp φ ψ x := zeroExtensionMap_comp Y φ.1 ψ.1 x φ.2 ψ.2

theorem int_zero [Fact p.Prime] {A : Type} [CommRing A] [Algebra (ZMod p) A] {β : B →* A} {X : LinearComplexDiagram A J} {Y : Cx (p ^ j) (J × SingleObj B)}
    {r : ∀ c, Y.M c →+ X.obj c.1} {a : GammaLift (X.cx p β)} {b : GammaLift (X.cx p (withZero β))} (h : GammaIntegralModel a Y (X.cx p β) r fun _ x => x)
    (s : GSph a (b.comap (sc J WithZero.coeMonoidHom)) 0 fun _ x => x) :
    GammaIntegralModel b (withZeroComplex Y) (X.cx p (withZero β)) (fun c => r (c.1, .star _)) fun _ x => x := by
  have z (c x) : act (X.cx p (withZero β)) c 0 x = 0 := (LinearComplexDiagram.action_complex_eq_smul p X _ c 0 x).trans (zero_smul A _)
  have n {c c' : J} (φ : c ⟶ c') (x) : ∀ b, r _ (withZeroScalarMap Y φ b x) = withZero β b • X.map φ (r _ x)
    | 0 => (r _).map_zero.trans (zero_smul A _).symm
    | (b : B) => h.1.nat (c := (c, .star _)) (c' := (c', .star _)) (φ, b) x
  exact .of_univ ⟨⟨fun c => h.1.isHom (c.1, .star _), fun φ x => n φ.1 x φ.2⟩, fun c => h.1.surj (c.1, .star _), fun c => h.1.ker (c.1, .star _),
    fun c => h.1.flat (c.1, .star _)⟩ (.id _) s (univ_withZero _ _ z z) h
end

variable {ι κ G : Type} {A B : ι → Type} [∀ i, CommRing (A i)] [∀ i, CommGroup (B i)] [CommRing κ] [CommGroup G]
  {β : ∀ i, B i →* A i} {γ : G →* κ} {ξ : (∀ i, A i) →+* κ}

theorem ultra_nat {Y : ∀ i, Cx m (J × SingleObj (B i))} {E q} (h : IsUltraMap β γ ξ Y E q) {c c'} (φ : c ⟶ c') (b : ∀ i, WithZero (B i)) (a : G)
    (e : ξ (fun i => withZero (β i) (b i)) = γ a) (n) (x : ∀ i, (Y i).M (c, .star _)) (hx : ∀ i, x i ∈ DifferentialGrading.X n) :
    q c' n (fun i => withZeroScalarMap (Y i) φ (b i) (x i)) = E.map (i := (c, .star _)) (j := (c', .star _)) (φ, a) (q c n x) := by
  classical
  obtain ⟨U, v, rfl⟩ : ∃ (U : Set ι) (v : ∀ i, B i), b = fun i => if i ∈ U then (v i : WithZero (B i)) else 0 := by
    choose! v hv using fun i => (WithZero.ne_zero_iff_exists (x := b i)).1
    exact ⟨{i | b i ≠ 0}, v, funext fun i => by by_cases z : b i = 0 <;> simp [z, hv]⟩
  have k : ξ (fun i => if i ∈ U then 1 else 0) * ξ (fun i => β i (v i)) = γ a := by
    rw [← e, ← map_mul]; congr 1; funext i; by_cases z : i ∈ U <;> simp [z, withZero]
  have one : ξ (fun i => if i ∈ U then 1 else 0) = 1 := by
    refine (isUnit_of_mul_isUnit_left (k ▸ (Group.isUnit a).map γ)).mul_eq_left.1 ?_
    rw [← map_mul]; congr 1; funext i; by_cases z : i ∈ U <;> simp [z]
  rw [one, one_mul] at k
  rw [h.nat φ v a k n x hx, ← sub_eq_zero, ← map_sub]
  exact h.ultra _ _ _ U one (fun i => sub_mem (FreeDiagramCells.mem_cast ((isHom_zeroExtensionMap _ _ _).deg (hx i))) (FreeDiagramCells.map_mem (Y i) _ (hx i))) fun i z => by
    simp only [Pi.sub_apply, if_pos z]; exact sub_self _

theorem exists_ultra {Y : ∀ i, Cx m (J × SingleObj (B i))} {E q} (h : IsUltraMap β γ ξ Y E q) {P : Cx m (J × SingleObj (mon β γ ξ))}
    (g : ∀ i, GradedNaturalMap P ((withZeroComplex (Y i)).comap (sc J (monAt β γ ξ i))) 0) (ch : ∀ i, (g i).CommutesWithDifferential) :
    ∃ H : GradedNaturalMap P (E.comap (sc J (pullbackMonoidSnd β γ ξ))) 0, H.CommutesWithDifferential ∧ ∀ c n, ∀ x ∈ DifferentialGrading.X n, H.f c x = q c.1 n fun i => (g i).f c x := by
  have k (c) : ∃ H : P.M c →+ E.M (c.1, .star _), ∀ n, ∀ x ∈ DifferentialGrading.X n, H x = q c.1 n fun i => (g i).f c x :=
    let ⟨s, h⟩ := (P.isDG c).exists_glue (N := E.M (c.1, .star _)) fun n => ((q c.1 n).comp (AddMonoidHom.pi fun i => (g i).f c)).toZModLinearMap m
    ⟨s.toAddMonoidHom, h⟩
  choose H e using k
  have mem {c n} {x : P.M c} (hx : x ∈ DifferentialGrading.X n) (i) : (g i).f c x ∈ DifferentialGrading.X n := FreeDiagramCells.mem_cast ((g i).deg c hx)
  refine ⟨⟨H, fun c n x hx => ?_, fun {c c'} φ => hext ((H c').comp (P.map φ)) ((E.map ((sc J (pullbackMonoidSnd β γ ξ)).map φ)).comp (H c)) fun n x hx => ?_⟩,
    fun c => hext (AddMonoidHom.comp d (H c)) ((H c).comp d) fun n x hx => ?_, e⟩
  · rw [add_zero]; exact e c n x hx ▸ h.deg _ _ _ (mem hx)
  · exact (e c' n _ (FreeDiagramCells.map_mem P φ hx)).trans <| (congrArg (q _ n) (funext fun i => (g i).nat φ x)).trans <|
      (ultra_nat h φ.1 (pullbackMonoidFst β γ ξ φ.2) _ (map_pullbackMonoidToRings β γ ξ φ.2) n _ (mem hx)).trans (congrArg _ (e c n x hx).symm)
  · exact (congrArg d (e c (n - 1 + 1) x (FreeDiagramCells.mem_cast hx))).trans <| (h.comm _ _ _ (mem (FreeDiagramCells.mem_cast hx))).trans <|
      (congrArg (q _ _) (funext fun i => ch i c x)).trans (e c _ _ ((P.isDG c).d_mem hx)).symm

set_option backward.isDefEq.respectTransparency true in
theorem mk_proj {M : ∀ i, DGModule (A i)} {n : ℤ} {x : Patched (RingHom.id (∀ i, A i)) M} (h : x ∈ DifferentialGrading.X n) : pat.mk ξ M n (fun i => pat.proj M i x) = pat.ofPi ξ M x := by
  refine pat.induct_deg h (fun c x m => ?_) fun x y a b => ?_
  · simp only [LinearMap.map_smulₛₗ, pat.proj_mk _ m, pat.ofPi_mk ξ m]
    exact (pat.mk ξ M n).map_smulₛₗ c x
  · simp only [map_add, ← a, ← b]
    exact (pat.mk ξ M n).map_add _ _

variable [Fact p.Prime] [∀ i, Algebra (ZMod p) (A i)] [Algebra (ZMod p) κ]

theorem int_patch {X : ∀ i, LinearComplexDiagram (A i) J} {a : ∀ i, GammaLift ((X i).cx p (withZero (β i)))} {c : GammaLift (productLiftComplex p β γ ξ X)} {b : GammaLift (patchedComplex p γ ξ X)}
    {Y : ∀ i, Cx (p ^ j) (J × SingleObj (B i))} {r : ∀ i c, (Y i).M c →+ (X i).obj c.1} {E : Cx (p ^ j) (J × SingleObj G)} {N ρ q f}
    (pa : Patchable p β γ ξ) (pr : ∀ i c, Module.Projective (A i) ((X i).obj c))
    (s : ∀ i, GSph c ((a i).comap (sc J (monAt β γ ξ i))) 0 fun j => pat.proj (fun i => (X i).obj j.1) i)
    (t : GSph c (b.comap (sc J (pullbackMonoidSnd β γ ξ))) 0 fun j => pat.ofPi ξ fun i => (X i).obj j.1)
    (h : ∀ i, GammaIntegralModel (a i) (withZeroComplex (Y i)) ((X i).cx p (withZero (β i))) (fun c => r i (c.1, .star _)) fun _ x => x)
    (hr : IsRed E N ρ) (sca : Scalar γ N) (hq : IsUltraMap β γ ξ Y E q) (hf : IsMap (𝟭 _) (patchedComplex p γ ξ X) N 0 f)
    (sq : ∀ c n (x : ∀ i, (Y i).M (c, .star _)), (∀ i, x i ∈ DifferentialGrading.X n) → ρ _ (q c n x) = f (c, .star _) (pat.mk ξ _ n fun i => r i (c, .star _) (x i))) :
    GammaIntegralModel b E N ρ f := by
  have m := (complexHomMk t.isMap ≫ (comapF p (sc J (pullbackMonoidSnd β γ ξ))).map (complexHomMk hf)).2
  refine .of_univ hr hf t (pa J X pr N sca) ⟨isRed_comap hr _, m, fun σ C cell v hv => ?_⟩
  choose g ch e using fun i => (((h i).comap _).pre (s i)).at σ cell hv
  obtain ⟨H, cH, eH⟩ := exists_ultra hq g ch
  let w := (red σ C).comp (.ofNat hv.isMap.1) 0
  refine ⟨H.f, cH.isOver, fun k => hext (M := N.M (k.1, .star _)) ((ρ (k.1, .star _)).comp (H.f k)) ((w.comp (.ofNat m.1) 0).f k) fun n x hx => ?_⟩
  exact (congrArg (ρ (k.1, .star _)) (eH k n x hx)).trans <| (sq k.1 n _ fun i => FreeDiagramCells.mem_cast ((g i).deg k hx)).trans <| congrArg (f _) <|
    (congrArg (pat.mk ξ (fun i => (X i).obj k.1) n) (funext fun i => e i k x)).trans (mk_proj (x := w.f k x) (FreeDiagramCells.mem_cast (w.deg k hx)))

end IntegralLifts
end ArtinAllFields.GammaSpaceModel
