import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.FiniteEnds
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedField
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Kunneth.RowDiagonal
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.DiscFibreChangeOfRings.ListPolynomials

noncomputable section

namespace ArtinAllFieldsProofs.DiscComplexOperators
open CategoryTheory _root_.ArtinAllFields ArtinAllFields.Cx ArtinAllFields.EF ArtinAllFields.EF.Sh

section Push
variable {p N : ℕ} [Fact p.Prime] {K R R' : Type} [Field K] [NumberField K] [CommRing R] [CommRing R'] {X : Side p K} {S : Set (Pl K)}
open ArtinAllFields.EF.Sh.ExactFreeChains

theorem push_push_self (φ : R →+* R') (ψ : R' →+* R) (h : ψ.comp φ = .id R) (T : Oper N R X S) : (T.push φ S).push ψ S = T := by
  refine Oper.push_eq ψ le_rfl _ fun C C' w k x => ?_
  obtain ⟨C₀, w₀, h₀⟩ := exists_res (N := N) (X := X) φ (le_refl S) C
  obtain ⟨y, rfl⟩ := h₀.bijective.2 x
  let u : C₀.W →ₛₗ[RingHom.id R] C'.W := { toFun := fun v => w (w₀ v)
                                           map_add' := fun a b => by simp
                                           map_smul' := fun r v => by simp [RingHom.congr_fun h r, show ψ (φ r) = r from RingHom.congr_fun h r] }
  have ku : IsChange u (C₀.sys (cong p K N)) (C'.sys (cong p K N)) :=
    ⟨h₀.isChange.act.trans k.act, fun γ f => (congrArg (⇑w ∘ ·) (h₀.isChange.eqv γ f)).trans (k.eqv γ _),
      fun s f m => k.sub s _ (h₀.isChange.sub s f m), fun s f m => k.null s _ (h₀.isChange.null s f m)⟩
  have e (z) : change w (C.sys (cong p K N)) (C'.sys (cong p K N)) (change w₀ (C₀.sys (cong p K N)) (C.sys (cong p K N)) z) =
      change u (C₀.sys (cong p K N)) (C'.sys (cong p K N)) z := by
    induction z using ArtinAllFields.Ch.Sys.Ch.ind with
    | of s f m => rw [h₀.isChange.of m, k.of (h₀.isChange.sub s f m), ku.of m]; rfl
    | add a b ha hb => simp only [map_add, ha, hb]
  have q : AreCompatibleFamilies (RingHom.id R) T.ch T.ch := fun D D' v kv z => by
    have e : locOp (N := N) S (fun f => v (f 1)) = (⇑v ∘ ·) := by ext; simp [locOp]
    have m := PatchedKunneth.Row.isMap_change kv
    rw [← e] at m
    rw [← PatchedKunneth.Row.map_eq_change kv, ← e]
    exact LinearMap.congr_fun (T.isNat_operator_ch D D' _ m m) z
  rw [e, Oper.ov_ch_push_ch φ (le_refl S) T C₀ C w₀ h₀.isChange, e]
  exact q _ _ u ku y
end Push

section Aug
variable {A G : Type} [CommRing A] [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

theorem integral_one (x : ArtinSoluble.Iwasawa A G) : ArtinSoluble.Iwasawa.integral x 1 = ArtinSoluble.Iwasawa.aug A G x := by
  rw [ArtinSoluble.Iwasawa.integral_eq (U := ⊤) (fun _ _ _ => rfl), ArtinSoluble.Iwasawa.aug_eq ⊤]
  induction ArtinSoluble.Iwasawa.proj ⊤ x using ArtinSoluble.Iwasawa.Level.induction with
  | single g a => rw [ArtinSoluble.Iwasawa.evalLevel_single]; simp [ArtinSoluble.Iwasawa.Integral.lev_apply]
  | add x y hx hy => simp only [map_add, hx, hy]
end Aug

section Iso
variable {A R : Type} [CommRing A] [CommRing R] (x : A →+* R)

theorem rankAt_conj {Y Y' Z Z' : ArtinAllFields.OperatorCalculus.Cx A} {f : Y ⟶ Y'} {g : Z ⟶ Z'} (a : Y ≅ Z) (b : Y' ≅ Z') (h : f ≫ b.hom = a.hom ≫ g) {i r}
    (k : ArtinAllFields.OperatorCalculus.RankAt x f i r) : ArtinAllFields.OperatorCalculus.RankAt x g i r := by
  have e : g = a.inv ≫ f ≫ b.hom := by rw [h, Iso.inv_hom_id_assoc]
  exact e ▸ (k.postcomp b.hom).precomp a.inv

theorem perf_iso {u : A} {Y Y' : ArtinAllFields.OperatorCalculus.Cx A} (e : Y ≅ Y') (h : Perf u Y) : Perf u Y' := by
  obtain ⟨r, h⟩ := h
  refine ⟨r, fun i => (h i).imp fun k hk => rankAt_conj _ e e ?_ hk⟩
  simp

theorem betti_unit {u v : A} (hv : IsUnit v) {Y : ArtinAllFields.OperatorCalculus.Cx A} {r} (h : Betti u Y r) : Betti (u * v) Y r := fun i =>
  (h i).imp fun k hk => by
    rw [mul_pow, mul_comm, ← smul_smul]
    exact hk.smul _

theorem near_conj {Y Y' Z Z' : ArtinAllFields.OperatorCalculus.Cx A} {f : Y ⟶ Y'} {g : Z ⟶ Z'} (a : Y ≅ Z) (b : Y' ≅ Z') (h : f ≫ b.hom = a.hom ≫ g) (k : Near x f) : Near x g := by
  let m : CochainComplex.mappingCone f ≅ CochainComplex.mappingCone g :=
    { hom := CochainComplex.mappingCone.map f g a.hom b.hom h
      inv := CochainComplex.mappingCone.map g f a.inv b.inv (by rw [Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc])
      hom_inv_id := by rw [← CochainComplex.mappingCone.map_comp]; simp [CochainComplex.mappingCone.map_id]
      inv_hom_id := by rw [← CochainComplex.mappingCone.map_comp]; simp [CochainComplex.mappingCone.map_id] }
  exact fun i => rankAt_conj x m m (by simp) (k i)

theorem homologyMap_zero {Y Y' : ArtinAllFields.OperatorCalculus.Cx A} (f : Y ⟶ Y') (k : ℤ)
    (h : ∀ v, (Y.d k (k + 1)).hom v = 0 → ∃ u, (Y'.d (k - 1) k).hom u = (f.f k).hom v) : HomologicalComplex.homologyMap f k = 0 := by
  rw [← cancel_epi (Y.homologyπ k), HomologicalComplex.homologyπ_naturality, Limits.comp_zero]
  refine ModuleCat.hom_ext (LinearMap.ext fun c => ?_)
  have z : (Y.d k (k + 1)).hom ((Y.iCycles k).hom c) = 0 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (Y.iCycles_d k (k + 1))) c
  obtain ⟨u, hu⟩ := h _ z
  have inj : Function.Injective (Y'.iCycles k).hom := (ModuleCat.mono_iff_injective _).1 inferInstance
  have : (HomologicalComplex.cyclesMap f k).hom c = (Y'.toCycles (k - 1) k).hom u := by
    apply inj
    have l := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (HomologicalComplex.cyclesMap_i f k)) c
    have r := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (Y'.toCycles_i (k - 1) k)) u
    exact l.trans (hu.symm.trans r.symm)
  show (Y'.homologyπ k).hom ((HomologicalComplex.cyclesMap f k).hom c) = 0
  rw [this]
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (Y'.toCycles_comp_homologyπ (k - 1) k)) u
end Iso

section Ker
variable {R : Type} [CommRing R]

theorem exists_res_ker {Y X Z : ArtinAllFields.OperatorCalculus.Cx R} {i : Y ⟶ X} {q : X ⟶ Z} (sp : ArtinAllFields.CyclicPatchedModules.IsSplit i q) {t : X ⟶ X} {t' : Z ⟶ Z} (h : t ≫ q = q ≫ t') :
    ∃ s : Y ⟶ Y, s ≫ i = i ≫ t := by
  choose r s a b c using sp.2
  have key (n) : i.f n ≫ t.f n ≫ r n ≫ i.f n = i.f n ≫ t.f n := by
    have hn : t.f n ≫ q.f n = q.f n ≫ t'.f n := by rw [← HomologicalComplex.comp_f, ← HomologicalComplex.comp_f, h]
    have z : i.f n ≫ q.f n = 0 := by rw [← HomologicalComplex.comp_f, sp.1]; rfl
    calc i.f n ≫ t.f n ≫ r n ≫ i.f n = i.f n ≫ t.f n ≫ (r n ≫ i.f n + q.f n ≫ s n) := by
          rw [Preadditive.comp_add, Preadditive.comp_add, ← Category.assoc (t.f n) (q.f n), hn, Category.assoc, ← Category.assoc (i.f n) (q.f n), z,
            Limits.zero_comp, add_zero]
      _ = _ := by rw [c, Category.comp_id]
  refine ⟨⟨fun n => i.f n ≫ t.f n ≫ r n, fun n m _ => ?_⟩, HomologicalComplex.hom_ext _ _ fun n => ?_⟩
  · have : IsSplitMono (i.f m) := IsSplitMono.mk' ⟨r m, a m⟩
    rw [← cancel_mono (i.f m)]
    simp only [Category.assoc]
    rw [key m, ← i.comm n m, reassoc_of% (key n), t.comm, ← Category.assoc, i.comm, Category.assoc]
  · simp only [HomologicalComplex.comp_f, Category.assoc, key]
end Ker

end ArtinAllFieldsProofs.DiscComplexOperators
