import Gln.ArtinConjecture.AllFields.GammaSpaces.IntegralLifts.ModulusLifting
import Gln.ArtinConjecture.AllFields.GammaSpaces.IntegralLifts.Defs
import Gln.ArtinConjecture.AllFields.GammaSpaces.SphericalLifts.KanExtension
open CategoryTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ArtinAllFields.GammaSpaceModel
open Ch ArtinAllFields.SphereSpectrum
variable {p m j : ℕ} {I J : Type} [SmallCategory I] [SmallCategory J] {u : I ⥤ J}

namespace IntegralLifts

theorem of_basis {ι M N : Type} [AddCommGroup M] [AddCommGroup N] [Module (ZMod m) M] [Module (ZMod p) N] (σ : ZMod m →+* ZMod p)
    (β : Module.Basis ι (ZMod m) M) (γ : Module.Basis ι (ZMod p) N) (ρ : M →+ N) (h : ∀ i, ρ (β i) = γ i) :
    Function.Surjective ρ ∧ (∀ x, ρ x = 0 → ∃ y : M, p • y = x) ∧ ∀ q ≠ 0, q * p ∣ m → ∀ x, q • x = 0 → ρ x = 0 := by
  classical
  have sm (c : ZMod m) (x) : ρ (c • x) = σ c • ρ x := by
    obtain ⟨c, rfl⟩ := ZMod.intCast_surjective c
    rw [map_intCast, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, map_zsmul]
  have k (x i) : γ.repr (ρ x) i = σ (β.repr x i) := by
    obtain ⟨v, rfl⟩ := β.repr.symm.surjective x
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add a b x y => simp only [map_add, Finsupp.add_apply, x, y]
    | single a c => simp [sm, h, Finsupp.single_apply, apply_ite σ]
  refine ⟨fun y => ?_, fun x z => ?_, fun q n dv x z => γ.ext_elem fun i => ?_⟩
  · exact (Submodule.span_le (p := AddSubgroup.toZModSubmodule p ρ.range)).2 (Set.range_subset_iff.2 fun i => ⟨_, h i⟩) (γ.mem_span y)
  · change x ∈ (nsmulAddMonoidHom (α := M) p).range
    rw [← β.linearCombination_repr x, Finsupp.linearCombination_apply]
    refine sum_mem fun i _ => ?_
    obtain ⟨c, e⟩ := ZMod.intCast_surjective (β.repr x i)
    obtain ⟨c, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd c p).1 (by simpa [z, ← e] using (k x i).symm)
    exact ⟨c • β i, by simp only [← e, Int.cast_smul_eq_zsmul, mul_smul, natCast_zsmul]; rfl⟩
  · obtain ⟨c, e⟩ := ZMod.intCast_surjective (β.repr x i)
    have a := (ZMod.intCast_zmod_eq_zero_iff_dvd (q * c) m).1 (by simpa [e] using congrArg (β.repr · i) z)
    have b : (p : ℤ) ∣ c := Int.dvd_of_mul_dvd_mul_left (a := q) (by omega) (dvd_trans (by exact_mod_cast dv) a)
    simpa [k, ← e, ZMod.intCast_zmod_eq_zero_iff_dvd] using b

theorem tot_basis {S : ℕ → Type} (C : ChainComplex (ModuleCat.{0} (ZMod p)) ℕ) (β : ∀ n, Module.Basis (S n) (ZMod p) (C.X n)) :
    ∃ b : Module.Basis (Σ n, S n) (ZMod p) (Tot C), ∀ s, b s = Tot.of C s.1 (β _ s.2) := by
  classical
  have h (s) : DFinsupp.basis β s = DFinsupp.single s.1 (β s.1 s.2) := by simp [DFinsupp.basis]
  exact ⟨DFinsupp.basis β, h⟩

section
variable (σ : ZMod m →+* ZMod p) (A : I ⥤ GSp)

theorem redFn_of (i n x) : redFn σ A i (Tot.of ((ch (ZMod m)).obj (A.obj i)) n x) =
    Tot.of ((ch (ZMod p)).obj (A.obj i)) n (linCoef σ ((flatResolution.obj (A.obj i)).obj (.op ⟨n⟩)) x) :=
  DirectSum.toAddMonoid_of (β := fun n => ((ch (ZMod m)).obj (A.obj i)).X n) _ n x

theorem redFn_map (B : I ⥤ GSp) {i j} (f : A.obj i ⟶ B.obj j) (x) :
    redFn σ B j (Tot.map ((ch (ZMod m)).map f) x) = Tot.map ((ch (ZMod p)).map f) (redFn σ A i x) := by
  induction x using Tot.induct with
  | of n x => rw [Tot.map_of, redFn_of, redFn_of, Tot.map_of]; exact congrArg _ (linCoef_map σ ((flatResolution.map f).app _) x)
  | add x y a b => rw [map_add, map_add, a, b, map_add, map_add]

def red : GradedNaturalMap (stableChainComplex m A) (stableChainComplex p A) 0 where
  f := redFn σ A
  deg i n x h := by
    obtain rfl | ⟨k, y, rfl, rfl⟩ := Tot.mem_cases (C := (ch (ZMod m)).obj (A.obj i)) h
    · exact (redFn σ A i).map_zero ▸ zero_mem _
    · exact ⟨_, (redFn_of σ A i k y).symm⟩
  nat φ := redFn_map σ A A (A.map φ)

theorem red_facts (i) : Function.Surjective (redFn σ A i) ∧ (∀ x, redFn σ A i x = 0 → ∃ y : (stableChainComplex m A).M i, p • y = x) ∧
    ∀ q ≠ 0, q * p ∣ m → ∀ x, q • x = 0 → redFn σ A i x = 0 := by
  have k (p) := tot_basis ((ch (ZMod p)).obj (A.obj i)) fun n => stableChainBasis _ (A.obj i) (.op ⟨n⟩)
  choose b h using k
  refine of_basis σ (b m) (b p) (redFn σ A i) fun s => ?_
  rw [h, h]
  exact (redFn_of σ A i _ _).trans (congrArg _ ((congrArg _ (stableChainBasis_apply _ _)).trans ((linCoef_linMk σ _).trans (stableChainBasis_apply _ _).symm)))

theorem red_red : (red σ A).Red := by
  refine ⟨fun i (x : Tot ((ch (ZMod m)).obj (A.obj i))) => ?_, fun i => (red_facts σ A i).1, fun i => (red_facts σ A i).2.1⟩
  change d (M := Tot ((ch (ZMod p)).obj (A.obj i))) (redFn σ A i x) = redFn σ A i (d (M := Tot ((ch (ZMod m)).obj (A.obj i))) x)
  induction x using Tot.induct with
  | of n x => rw [Tot.d_of, redFn_of, redFn_of, Tot.d_of]; exact congrArg _ (linCoef_d σ _ _ _ x).symm
  | add x y a b => rw [map_add, map_add, a, b, map_add, map_add]
end

theorem complexToDerived_comap_congr {Y Z : Cx p J} {f g : Y ⟶ Z} (h : (cxD p J).map f = (cxD p J).map g) :
    (cxD p I).map ((comapF p u).map f) = (cxD p I).map ((comapF p u).map g) := by
  obtain ⟨F, α, -⟩ := exists_derivedRestriction p u
  exact (NatIso.naturality_1 α f).symm.trans (Eq.trans (by rw [Functor.comp_map, h]; rfl) (NatIso.naturality_1 α g))

theorem exists_over {P X Y : Cx p I} (fr : P.Free) (f : P ⟶ Y) (s : X ⟶ Y) (q : ∀ i, IsQuasiIsomorphism (s.fn i)) : ∃ g, (cxD p I).map (g ≫ s) = (cxD p I).map f :=
  have := (isIso_complexToDerived_map_iff s).2 q
  (complexToDerived_map_surjective fr ((cxD p I).map f ≫ inv ((cxD p I).map s))).imp fun g h => by simp [h]

theorem null_over {P X Y : Cx p I} (fr : P.Free) (f g : P ⟶ X) (s : X ⟶ Y) (q : ∀ i, IsQuasiIsomorphism (s.fn i))
    (h : (cxD p I).map (f ≫ s) = (cxD p I).map (g ≫ s)) : Null (𝟭 I) P X 0 fun i x => f.fn i x - g.fn i x :=
  have := (isIso_complexToDerived_map_iff s).2 q
  null_of_complexToDerived_map_eq fr (by simpa [cancel_mono] using h)

theorem res_square {X : Cx p I} {Y : Cx p J} (R R' : X.Res) (S S' : Y.Res) {f a a'} (hf : IsMap u X Y 0 f) (ha : IsMap u R.P S.P 0 a)
    (ha' : IsMap u R'.P S'.P 0 a') (z : Null u R.P Y 0 fun i x => f i (R.ε i x) - S.ε _ (a i x))
    (z' : Null u R'.P Y 0 fun i x => f i (R'.ε i x) - S'.ε _ (a' i x)) {s t}
    (hs : (cxD p I).map (s ≫ complexHomMk R'.isMap) = (cxD p I).map (complexHomMk R.isMap)) (ht : (cxD p J).map (t ≫ complexHomMk S'.isMap) = (cxD p J).map (complexHomMk S.isMap)) :
    Null u R.P S'.P 0 fun i x => a' i (s.fn i x) - t.fn _ (a i x) := by
  let o {X : Cx p I} {Y f} (h : IsMap u X Y 0 f) : X ⟶ (comapF p u).obj Y := ⟨f, isMap_comap.2 h⟩
  have e := complexToDerived_map_eq_of_null (f := complexHomMk R.isMap ≫ o hf) (g := o ha ≫ (comapF p u).map (complexHomMk S.isMap)) (null_comap.2 z)
  have e' := complexToDerived_map_eq_of_null (f := complexHomMk R'.isMap ≫ o hf) (g := o ha' ≫ (comapF p u).map (complexHomMk S'.isMap)) (null_comap.2 z')
  refine null_comap.1 (null_over R.free (s ≫ o ha') (o ha ≫ (comapF p u).map t) ((comapF p u).map (complexHomMk S'.isMap)) (fun _ => S'.qis _) ?_)
  replace ht := complexToDerived_comap_congr (u := u) ht
  rw [(comapF p u).map_comp] at ht
  simp only [Functor.map_comp, Category.assoc] at hs ht e e' ⊢
  rw [ht, ← e, ← e', reassoc_of% hs]

theorem rigid_of_univ {X : Cx p I} {Y N : Cx p J} {f} (h : SphereSpectrum.Pat.Univ u X Y N f) (hf : IsMap u X Y 0 f) (R' : X.Res) (S' : Y.Res) {a'}
    (ha' : IsMap u R'.P S'.P 0 a') (z' : Null u R'.P Y 0 fun i x => f i (R'.ε i x) - S'.ε _ (a' i x)) : SphereSpectrum.Pat.Rigid u R'.P S'.P N a' := by
  obtain ⟨R, S, a, ha, z, r⟩ := h
  have ex {I : Type} [SmallCategory I] {X : Cx p I} (R R' : X.Res) : ∃ s s', (cxD p I).map (s ≫ complexHomMk R'.isMap) = (cxD p I).map (complexHomMk R.isMap) ∧
      (cxD p I).map (s' ≫ complexHomMk R.isMap) = (cxD p I).map (complexHomMk R'.isMap) ∧ Null (𝟭 I) R'.P R'.P 0 fun i x => x - s.fn i (s'.fn i x) := by
    obtain ⟨s, h⟩ := exists_over R.free (complexHomMk R.isMap) (complexHomMk R'.isMap) R'.qis
    obtain ⟨s', h'⟩ := exists_over R'.free (complexHomMk R'.isMap) (complexHomMk R.isMap) R.qis
    exact ⟨s, s', h, h', null_over R'.free (𝟙 _) (s' ≫ s) (complexHomMk R'.isMap) R'.qis (by
      rw [Category.id_comp, Category.assoc, Functor.map_comp, h, ← Functor.map_comp, h'])⟩
  obtain ⟨s, s', hs, hs', ns⟩ := ex R R'
  obtain ⟨t, t', ht, ht', nt⟩ := ex S S'
  have c := res_square R R' S S' hf ha ha' z z' hs ht
  have c' := res_square R' R S' S hf ha' ha z' z hs' ht'
  refine ⟨fun n h hh => ?_, fun n g hg k => ?_⟩
  · obtain ⟨g, hg, k⟩ := r.surj n (fun i x => h i (s.fn i x)) (s.2.comp (n := n) hh :)
    have k₁ : Null u R'.P N n fun i x => h i (s.fn i (s'.fn i x)) - g _ (a i (s'.fn i x)) := (s'.2.comp_null (n := n) k :)
    have k₂ : Null u R'.P N n fun i x => h i (x - s.fn i (s'.fn i x)) := (ns.comp (n := n) hh :)
    have k₃ : Null u R'.P N n fun i x => g _ (a i (s'.fn i x) - t'.fn _ (a' i x)) := (c'.comp (n := n) hg :)
    exact ⟨fun j y => g j (t'.fn j y), (t'.2.comp (n := n) hg :), ((k₂.plus k₁).plus k₃).congr fun i x => by
      rw [hh.map_sub, hg.map_sub, sub_add_sub_cancel]; exact sub_add_sub_cancel _ _ _⟩
  · have k₁ : Null u R.P N n fun i x => g _ (a' i (s.fn i x)) := (s.2.comp_null (n := n) k :)
    have k₂ : Null u R.P N n fun i x => g _ (a' i (s.fn i x) - t.fn _ (a i x)) := (c.comp (n := n) hg :)
    have k₃ := r.inj n (fun j y => g j (t.fn j y)) (t.2.comp (n := n) hg :) ((k₁.sub k₂).congr fun i x => by rw [hg.map_sub]; exact sub_sub_cancel _ _)
    exact Null.congr (u := 𝟭 J) ((nt.comp (n := n) hg).plus (t'.2.comp_null (n := n) k₃)) fun j y => eq_sub_iff_add_eq.1 (hg.map_sub j _ _)

variable [Fact p.Prime]

theorem lifts_of_roof [NeZero m] {P Q R : Cx m I} {X Y Z : Cx p I} {ρ : GradedNaturalMap P X 0} {τ : GradedNaturalMap Q Y 0} {υ : GradedNaturalMap R Z 0} (hρ : ρ.Red) (hτ : τ.Red) (hυ : υ.Red)
    (fP : P.Free) (fX : X.Free) (φ' : P ⟶ R) (s' : Q ⟶ R) (φ : X ⟶ Z) (s : Y ⟶ Z) (k : X ⟶ Y) (q' : ∀ i, IsQuasiIsomorphism (s'.fn i)) (q : ∀ i, IsQuasiIsomorphism (s.fn i))
    (eφ : ∀ i x, υ.f i (φ'.fn i x) = φ.fn i (ρ.f i x)) (es : ∀ i x, υ.f i (s'.fn i x) = s.fn i (τ.f i x))
    (z : Null (𝟭 I) X Z 0 fun i x => s.fn i (k.fn i x) - φ.fn i x) : Lifts P τ fun i x => k.fn i (ρ.f i x) := by
  obtain ⟨h, e⟩ := exists_over fP φ' s' q'
  obtain ⟨H, e⟩ := null_gm (null_of_complexToDerived_map_eq fP e) 1
  obtain ⟨G, hG⟩ : ∃ G : GradedNaturalMap X Z 1, ∀ i x, G.f i (ρ.f i x) = υ.f i (H.f i x) := hρ.desc (H.comp υ 1)
  obtain ⟨g, hg⟩ : ∃ g : GradedNaturalMap X Y 0, ∀ i x, g.f i (ρ.f i x) = τ.f i (h.fn i x) := hρ.desc ((GradedNaturalMap.ofNat h.2.1).comp τ 0)
  have c : g.CommutesWithDifferential := fun i => (hρ.surj i).forall.2 fun x => by rw [hρ.ch, hg, hg, hτ.ch]; exact congrArg _ (h.2.comm i x)
  have t (i) : ∀ y, s.fn i (g.f i y) - φ.fn i y = d (G.f i y) + G.f i (d y) := (hρ.surj i).forall.2 fun x => by
    rw [hρ.ch, hG, hG, hυ.ch, ← map_add, ← e, map_sub, eφ, hg, ← es]; rfl
  obtain ⟨T, w⟩ := null_gm (null_over fX k (complexHomMk c.isMap) s q
    ((complexToDerived_map_eq_of_null (f := k ≫ s) z).trans (complexToDerived_map_eq_of_null (f := complexHomMk c.isMap ≫ s) ⟨_, G.isNat, t⟩).symm)) 1
  exact Lifts.htpy (φ := fun i x => g.f i (ρ.f i x)) ⟨.ofNat h.2.1, h.2.comm, fun i x => (hg i x).symm⟩ fP hτ (ρ.comp T 1) fun i x =>
    (w i _).trans (by rw [hρ.ch]; rfl)

theorem self_lifts (σ : ZMod (p ^ j) →+* ZMod p) {A B : I ⥤ GSp} (c : Cellular A) {k} (h : GSph (.self p A) (.self p B) 0 k) :
    Lifts (stableChainComplex (p ^ j) A) (red σ B) fun i x => k i ((red σ A).f i x) := by
  obtain ⟨C, φ, s, w, z⟩ := GSph.exists_roof_null_of_free (c p) (.id (.self p A)) (fun _ => quasiIso_id) h
  exact lifts_of_roof (red_red σ A) (red_red σ B) (red_red σ C) (c _) (c _) (stableChainHom _ φ) (stableChainHom _ s) (stableChainHom _ φ) (stableChainHom _ s) (complexHomMk h.isMap)
    ((quasiIso_chFn_iff_weakEquiv s).2 fun i => Formal.isEqv_nilpotent _ (NeZero.ne p) ⟨j, by exact_mod_cast ZMod.natCast_self (p ^ j)⟩ (w i))
    ((quasiIso_chFn_iff_weakEquiv s).2 w) (fun i => redFn_map σ A C (φ.app i)) (fun i => redFn_map σ B C (s.app i)) z

open SphericalLifts BarKanExtension in
theorem exists_cellular (B : I ⥤ GSp) : ∃ (A : _) (ε : A ⟶ B), Cellular A ∧ ∀ m, stableHomologyEquivalences m I ε := by
  refine ⟨_, aug B, fun m => ?_, fun m => isEqv_aug B (ZMod m)⟩
  have h := isBasis m (lan (𝟭 I) B) (Gen B) (fun t => t.1.obj (.last _)) (gen (𝟭 I) B) (bijective_gen (𝟭 I) B)
  exact ⟨_, _, _, h⟩

theorem exists_induced {P X : Cx p I} (fr : P.Free) (c : GammaLift P) (a : GammaLift X) (ε : c.sp ⟶ a.sp) (w : stableHomologyEquivalences p I ε) : ∃ t, GSph c a 0 t ∧ ∀ i, IsQuasiIsomorphism (t i) := by
  rw [SphericalLifts.stableHomologyEquivalences_iff_isIso_derivedChains] at w
  obtain ⟨t, e⟩ := complexToDerived_map_surjective fr ((c.iso.hom ≫ (chD _ I).map ε) ≫ a.iso.inv)
  exact ⟨t.fn, GammaLift.Induces.gSph_of_induces (φ := ε) (a.iso.eq_comp_inv.1 e), (isIso_complexToDerived_map_iff t).1 (by rw [e]; infer_instance)⟩

theorem exists_model {X : Cx p I} (a : GammaLift X) :
    ∃ (A : I ⥤ GSp) (t : _), Cellular A ∧ GSph (.self p A) a 0 t ∧ (∀ i, IsQuasiIsomorphism (t i)) ∧ ∃ ε : A ⟶ a.sp, ∀ m, stableHomologyEquivalences m I ε := by
  obtain ⟨A, ε, c, w⟩ := exists_cellular a.sp
  obtain ⟨t, h, q⟩ := exists_induced (c p) (.self p A) a ε (w p)
  exact ⟨A, t, c, h, q, ε, w⟩

theorem exists_sph {P Y X : Cx p I} (fr : P.Free) {c : GammaLift P} {b : GammaLift Y} {a : GammaLift X} {s t} (hs : GSph c a 0 s) (ht : GSph b a 0 t)
    (q : ∀ i, IsQuasiIsomorphism (t i)) : ∃ k, GSph c b 0 k ∧ Null (𝟭 I) P X 0 fun i x => s i x - t i (k i x) :=
  let ⟨k, e⟩ := exists_over fr (complexHomMk hs.isMap) (complexHomMk ht.isMap) q
  ⟨k.fn, .cancel_target k.2 ht q (hs.htpy (null_of_complexToDerived_map_eq fr e)), null_of_complexToDerived_map_eq fr e.symm⟩

omit [Fact p.Prime] in
theorem Lifts.null [NeZero m] {P E : Cx m I} {X Y N : Cx p I} {ρ : GradedNaturalMap P X 0} {r : GradedNaturalMap E N 0} {f : ∀ i, Y.M i → N.M i} (s t : ∀ i, X.M i → Y.M i)
    (hρ : ρ.Red) (hr : r.Red) (fr : P.Free) (hf : IsMap (𝟭 I) Y N 0 f) (z : Null (𝟭 I) X Y 0 fun i x => s i x - t i x)
    (h : Lifts P r fun i x => f i (t i (ρ.f i x))) : Lifts P r fun i x => f i (s i (ρ.f i x)) :=
  let ⟨T, w⟩ := null_gm (z.comp (n := 0) hf) 1
  h.htpy fr hr (ρ.comp T 1) fun i x => (hf.map_sub i _ _).symm.trans ((w i _).trans (by rw [hρ.ch]; rfl))

omit [Fact p.Prime] in
theorem isRed_comap {E : Cx (p ^ j) J} {N r} (h : SphereSpectrum.Pat.IsRed E N r) (u : I ⥤ J) : SphereSpectrum.Pat.IsRed (E.comap u) (N.comap u) fun i => r (u.obj i) :=
  ⟨⟨fun _ => h.isHom _, fun φ => h.nat (u.map φ)⟩, fun _ => h.surj _, fun _ => h.ker _, fun _ => h.flat _⟩

end IntegralLifts
open IntegralLifts
variable {X : Cx p I} {Y N : Cx p J} {E : Cx (p ^ j) J} {a : GammaLift X} {b : GammaLift Y} {r : ∀ i, E.M i →+ N.M i} {g : ∀ i, Y.M i → N.M i}

theorem GammaIntegralModel.at (h : GammaIntegralModel b E N r g) (σ : ZMod (p ^ j) →+* ZMod p) {A} (c : Cellular A) {t} (ht : GSph (.self p A) b 0 t) :
    Lifts (stableChainComplex (p ^ j) A) (.ofOver h.1.1) fun i x => g i (t i ((red σ A).f i x)) :=
  let ⟨_, o, e⟩ := h.lifts σ A c t ht; ⟨.ofOver o, fun i => (o.isHom i).comm, e⟩

variable [Fact p.Prime]

theorem GammaIntegralModel.of_model (hr : SphereSpectrum.Pat.IsRed E N r) (hg : IsMap (𝟭 J) Y N 0 g) {B t} (ht : GSph (.self p B) b 0 t) (q : ∀ i, IsQuasiIsomorphism (t i))
    (h : ∀ σ, Lifts (stableChainComplex (p ^ j) B) (.ofOver hr.1) fun i x => g i (t i ((red σ B).f i x))) : GammaIntegralModel b E N r g := by
  refine ⟨hr, hg, fun σ A c s hs => ?_⟩
  obtain ⟨k, hk, z⟩ := exists_sph (c p) hs ht q
  obtain ⟨K, cK, eK⟩ := self_lifts σ c hk
  obtain ⟨G, cG, eG⟩ := h σ
  obtain ⟨H, cH, eH⟩ := Lifts.null s (fun i x => t i (k i x)) (red_red σ A) (red_of hr) (c _) hg z
    ⟨K.comp G 0, cK.comp cG, fun i x => (eG i _).trans (congrArg (fun y => g i (t i y)) (eK i x))⟩
  exact ⟨H.f, cH.isOver, eH⟩

theorem GammaIntegralModel.comap (h : GammaIntegralModel b E N r g) (u : I ⥤ J) : GammaIntegralModel (b.comap u) (E.comap u) (N.comap u) (fun i => r (u.obj i)) fun i => g (u.obj i) := by
  obtain ⟨B, t, c, ht, q, -⟩ := exists_model b
  refine .of_model (B := u ⋙ B) (isRed_comap h.1 u) ((comapF p u).map (complexHomMk h.2)).2 (ht.comap u) (fun _ => q _) fun σ => ?_
  obtain ⟨G, c, e⟩ := h.at σ c ht
  exact ⟨G.comap u, fun i => c (u.obj i), fun i => e (u.obj i)⟩

theorem GammaIntegralModel.pre {X : Cx p J} {a : GammaLift X} (h : GammaIntegralModel b E N r g) {f} (s : GSph a b 0 f) : GammaIntegralModel a E N r fun i x => g i (f i x) :=
  ⟨h.1, (complexHomMk s.isMap ≫ complexHomMk h.2).2, fun σ A c _ ht => h.lifts σ A c _ (ht.comp s)⟩

theorem GammaIntegralModel.rigidity_of_comap (hr : SphereSpectrum.Pat.IsRed E N r) (hg : IsMap (𝟭 J) Y N 0 g) {f} (s : GSph a (b.comap u) 0 f)
    (o : ∀ (R : X.Res) (S : Y.Res) k, IsMap u R.P S.P 0 k → Null u R.P Y 0 (fun i x => f i (R.ε i x) - S.ε _ (k i x)) → RelativeObstructionVanishes u R.P S.P N k)
    (h : GammaIntegralModel a (E.comap u) (N.comap u) (fun i => r (u.obj i)) fun i x => g _ (f i x)) : GammaIntegralModel b E N r g := by
  obtain ⟨B, t, cB, ht, qt, -⟩ := exists_model b
  obtain ⟨A, v, cA, hv, qv, -⟩ := exists_model a
  obtain ⟨k, hk, z⟩ := exists_sph (cA p) (hv.comp s) (ht.comap u) fun _ => qt _
  replace o := o ⟨_, v, cA p, hv.isMap, qv⟩ ⟨_, t, cB p, ht.isMap, qt⟩ k (isMap_comap.1 hk.isMap) (null_comap.1 z)
  refine .of_model hr hg ht qt fun σ => ?_
  obtain ⟨K, cK, eK⟩ : Lifts (stableChainComplex (p ^ j) A) ((red σ B).comap u) fun i x => k i ((red σ A).f i x) := self_lifts (B := u ⋙ B) σ cA hk
  have l := Lifts.null (Y := Y.comap u) (fun i x => t _ (k i x)) (fun i x => f i (v i x)) (red_red σ A) (red_of h.1) (cA _)
    ((comapF p u).map (complexHomMk hg)).2 (z.neg.congr fun _ _ => neg_sub _ _) (h.at σ cA hv)
  have m := (complexHomMk ht.isMap ≫ complexHomMk hg).2
  exact (o.red (h := fun i => K.f i) (red_red σ A) (red_red σ B) eK).lifts (φ := (red σ B).comp (.ofNat m.1) 0) cK (cA _) (cB _) (red_of hr) (flat_pow hr)
    ((red_red σ B).ch.comp (h := .ofNat m.1) m.comm) (by simp only [show ∀ i x, k i ((red σ A).f i x) = _ from fun i x => (eK i x).symm] at l; exact l)

theorem GammaIntegralModel.of_univ (hr : SphereSpectrum.Pat.IsRed E N r) (hg : IsMap (𝟭 J) Y N 0 g) {f} (s : GSph a (b.comap u) 0 f) (v : SphereSpectrum.Pat.Univ u X Y N f)
    (h : GammaIntegralModel a (E.comap u) (N.comap u) (fun i => r (u.obj i)) fun i x => g _ (f i x)) : GammaIntegralModel b E N r g :=
  h.rigidity_of_comap hr hg s fun R S _ hk z => have t := rigid_of_univ v (isMap_comap.1 s.isMap) R S hk z; relativeObstructionVanishes_of_null hk (t.surj 0) (t.inj _)

end ArtinAllFields.GammaSpaceModel
