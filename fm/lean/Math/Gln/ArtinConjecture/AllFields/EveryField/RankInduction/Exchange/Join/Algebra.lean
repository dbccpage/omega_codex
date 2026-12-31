import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Join.NeighbourhoodDefs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Germs
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Compression.ChangeOfCoefficients
import Gln.ArtinConjecture.AllFields.RigidSpaces.RieszProjector.MinimalComplexes
namespace ArtinAllFields.EF.RankInduction₂.Ex.ExchangeJoin
open CategoryTheory IsLocalRing Function HomologicalComplex LocalRingUniversalProperty
variable {A T B B' H K : Type} [CommRing A] [CommRing T] [CommRing B] [CommRing B'] [CommRing H] [Field K]

theorem fac {f : B →+* B'} (su : Surjective f) {g : B →+* H} (l : RingHom.ker f ≤ RingHom.ker g) : ∃ h : B' →+* H, h.comp f = g :=
  ⟨_, f.liftOfSurjective_comp su ⟨g, l⟩⟩

theorem ker_fac {f : B →+* B'} (su : Surjective f) (h : B' →+* H) : RingHom.ker h = (RingHom.ker (h.comp f)).map f :=
  (Ideal.map_comap_of_surjective f su _).symm

theorem exists_quot [IsLocalRing B] {I : Ideal B} (l : I ≤ maximalIdeal B) :
    ∃ (B' : Type) (_ : CommRing B') (_ : IsLocalRing B') (f : B →+* B'), Surjective f ∧ RingHom.ker f = I :=
  have := Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top (maximalIdeal.isMaximal B).ne_top l)
  ⟨B ⧸ I, inferInstance, .of_surjective' _ Ideal.Quotient.mk_surjective, _, Ideal.Quotient.mk_surjective, Ideal.mk_ker⟩

theorem regular_of {f : B →+* B'} (su : Surjective f) {I} (k : RingHom.ker f = I) (r : IsRegularLocalRing (B ⧸ I)) : IsRegularLocalRing B' := by
  subst k; exact .of_ringEquiv (f.quotientKerEquivOfSurjective su)

theorem regular_map {f : B →+* B'} (su : Surjective f) {I} (k : RingHom.ker f ≤ I) (r : IsRegularLocalRing (B ⧸ I)) : IsRegularLocalRing (B' ⧸ I.map f) :=
  regular_of (f := (Ideal.Quotient.mk _).comp f) (Ideal.Quotient.mk_surjective.comp su)
    (by rw [← RingHom.comap_ker, Ideal.mk_ker, Ideal.comap_map_of_surjective' _ su, sup_of_le_left k]) r

theorem map_single (f : B →+* B') (w : B) : (Ideal.span {w}).map f = .span {f w} := by rw [Ideal.map_span, Set.image_singleton]

section
variable {ι : A →+* T} {N J J' 𝔮 : Ideal T} {ρ : A →+* B} {π : B →+* H} {g : T →+* H}

theorem germ_mono (l : J ≤ J') : germ π g J ≤ germ π g J' := Ideal.comap_mono (Ideal.map_mono l)
theorem germ_ker {h : H →+* B'} (l : J ≤ RingHom.ker (h.comp g)) : germ π g J ≤ RingHom.ker (h.comp π) :=
  Ideal.comap_mono (L := RingHom.ker h) (Ideal.map_le_iff_le_comap.2 l)

theorem map_invol {s : T →+* T} (h : ∀ r, s (s r) = r) : J.map s = J.comap s :=
  le_antisymm (Ideal.map_le_comap_of_inverse s s _ h) (Ideal.comap_le_map_of_inverse s s _ h)
theorem germ_invol {s : T →+* T} (h : ∀ r, s (s r) = r) : germ π (g.comp s) J = germ π g (J.comap s) := by rw [germ, ← Ideal.map_map, map_invol h, germ]

variable [IsLocalRing B] (nb : IsNbhd ι N 𝔮 ρ π g)
include nb

theorem germ_sup_of {I : Ideal B} (e : I.map π = J'.map g) : germ π g (J ⊔ J') = germ π g J ⊔ I := by
  have k : (J ⊔ J').map g = (germ π g J ⊔ I).map π := by rw [Ideal.map_sup, Ideal.map_sup, e, germ, Ideal.map_comap_of_surjective _ nb.surj]
  rw [germ, k, Ideal.comap_map_of_surjective' _ nb.surj]
  exact sup_of_le_left (le_sup_of_le_left (Ideal.comap_mono bot_le))

theorem germ_sup : germ π g (J ⊔ J') = germ π g J ⊔ germ π g J' := germ_sup_of nb (Ideal.map_comap_of_surjective _ nb.surj _)
theorem germ_sup_map (I : Ideal A) : germ π g (J ⊔ I.map ι) = germ π g J ⊔ I.map ρ :=
  germ_sup_of nb (by rw [Ideal.map_map, Ideal.map_map, show g.comp ι = π.comp ρ from RingHom.ext nb.comm])

theorem germ_sat : germ π g (sat J 𝔮) = germ π g J := by
  refine le_antisymm (Ideal.comap_mono (Ideal.map_le_iff_le_comap.2 fun r m => ?_))
    (germ_mono fun r m => (sat_iff nb.prime).2 ⟨1, nb.prime.one_notMem, by simpa⟩)
  obtain ⟨u, a, b⟩ := (sat_iff nb.prime).1 m
  exact (Ideal.unit_mul_mem_iff_mem _ ((nb.unit u).2 a)).1 (map_mul g _ _ ▸ Ideal.mem_map_of_mem g b)

theorem mem_germ {a} (m : ι a ∈ J) : ρ a ∈ germ π g J := Ideal.mem_comap.2 (nb.comm a ▸ Ideal.mem_map_of_mem g m)

theorem mem_max {x t} (e : π x = g t) : x ∈ maximalIdeal B ↔ t ∈ 𝔮 := by
  have : Nontrivial H := ⟨0, 1, fun e => (nb.unit 0).1 (by rw [map_zero, e]; exact isUnit_one) (zero_mem _)⟩
  have := nb.surj.isLocalHom
  rw [← not_iff_not, ← nb.unit, ← e]; simp

theorem ker_le : RingHom.ker π ≤ maximalIdeal B := fun _ m => (mem_max nb (Eq.trans m g.map_zero.symm)).2 (zero_mem _)

theorem ker_centre {h : H →+* B'} (k : RingHom.ker (h.comp π) = maximalIdeal B) : RingHom.ker (h.comp g) = 𝔮 := by
  ext t
  obtain ⟨x, e⟩ := nb.surj (g t)
  simp only [← mem_max nb e, ← k, RingHom.mem_ker, RingHom.comp_apply, e]
end

theorem exists_outer {M N : Type} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] (d : M →ₗ[K] N) : ∃ s : N →ₗ[K] M, ∀ x, d (s (d x)) = d x := by
  obtain ⟨r, h⟩ := d.rangeRestrict.exists_rightInverse_of_surjective d.range_rangeRestrict
  obtain ⟨s, rfl⟩ := r.exists_extend
  exact ⟨s, fun x => congrArg Subtype.val (LinearMap.congr_fun h ⟨_, x, rfl⟩)⟩

theorem homology_tens {Y : ArtinAllFields.OperatorCalculus.Cx K} {f : Y ⟶ Y} {j} (h : homologyMap f j = 0) {φ : K →+* B} (C : ArtinAllFields.OperatorCalculus.Coeff φ) : homologyMap (C.cx.map f) j = 0 := by
  obtain ⟨s, k⟩ := exists_outer (Y.d j (j + 1)).hom
  have z : (𝟙 _ - Y.d j (j + 1) ≫ ModuleCat.ofHom s) ≫ Y.d j (j + 1) = 0 := by ext; simp [k]
  have b := congrArg (Y.liftCycles _ (j + 1) (by simp) z ≫ Y.homologyπ j ≫ ·) h
  simp only [homologyπ_naturality, liftCycles_comp_cyclesMap_assoc, Limits.comp_zero] at b
  obtain ⟨M, q, _, a, e⟩ := (Y.liftCycles_comp_homologyπ_eq_zero_iff_up_to_refinements (j - 1) j (j + 1) (by simp) (by simp) _ _).1 b
  have := ModuleCat.projective_of_free (Module.Free.chooseBasis K (Y.X j))
  obtain ⟨a, b, e⟩ : ∃ a b, f.f j = a ≫ Y.d (j - 1) j + Y.d j (j + 1) ≫ b :=
    ⟨Projective.factorThru (𝟙 _) q ≫ a, ModuleCat.ofHom s ≫ f.f j, by simp [← e]⟩
  obtain ⟨a, b, e⟩ : ∃ (a : (C.cx.obj Y).X j ⟶ _) (b : _ ⟶ (C.cx.obj Y).X j), (C.cx.map f).f j = a ≫ (C.cx.obj Y).d (j - 1) j + (C.cx.obj Y).d j (j + 1) ≫ b :=
    ⟨C.F.map a, C.F.map b, (congrArg C.F.map e).trans (by rw [Functor.map_add, Functor.map_comp, Functor.map_comp]; rfl)⟩
  refine ArtinAllFields.OperatorCalculus.Mod.homologyMap_null ⟨1, by simp, a, b, 0, 0, ?_⟩
  rw [one_smul, e, add_sub_cancel_left, sub_self, Limits.zero_comp, sub_self]; exact zero_mem _

theorem ribbon_of_arc [IsDomain B] [IsDiscreteValuationRing B] {g : T →+* B} {J : Ideal T} {w : T} {I : ℕ → Ideal T} (e : (maximalIdeal B).comap g = J)
    (ir : Irreducible (g w)) (a : ∀ m, I m ≤ (Ideal.span {g w ^ m}).comap g) (b : ∀ m, w ^ m ∈ I m) (c : ∀ m, J ≤ sat (I m ⊔ .span {w}) J) : RibbonAt w I J := by
  have q : J.IsPrime := e ▸ inferInstance
  have un {u} (h : u ∉ J) : IsUnit (g u) := by simpa [← e] using h
  have one (r) : r ∈ J ↔ g w ∣ g r := by rw [← e, ir.maximalIdeal_eq]; exact Ideal.mem_span_singleton
  replace a {m r} (h : r ∈ I m) : g w ^ m ∣ g r := Ideal.mem_span_singleton.1 (a m h)
  have key (m r) : r ∈ sat (I m) J ↔ g w ^ m ∣ g r := by
    rw [sat_iff q]
    refine ⟨fun ⟨u, h, k⟩ => (un h).dvd_mul_left.1 (map_mul g _ _ ▸ a k), fun d => ?_⟩
    suffices ∀ j ≤ m, ∃ u ∉ J, ∃ s, u * r - w ^ j * s ∈ I m from
      let ⟨u, h, s, k⟩ := this m le_rfl
      ⟨u, h, (Submodule.sub_mem_iff_left _ (Ideal.mul_mem_right s _ (b m))).1 k⟩
    intro j l
    induction j with
    | zero => exact ⟨1, q.one_notMem, r, by simp⟩
    | succ j ih =>
      obtain ⟨u, h, s, k⟩ := ih (by omega)
      have : g w ^ j * g w ∣ g w ^ j * g s := by simpa [pow_succ] using (pow_dvd_pow _ l).trans (dvd_sub (d.mul_left (g u)) (a k))
      obtain ⟨u', h', s', k'⟩ := (sat_sup q).1 (c m ((one s).2 ((mul_dvd_mul_iff_left (pow_ne_zero _ ir.ne_zero)).1 this)))
      exact ⟨u' * u, q.mul_notMem h' h, s', of_eq (add_mem (Ideal.mul_mem_left _ u' k) (Ideal.mul_mem_left _ (w ^ j) k'))⟩
  have o : sat (I 1) J = J := by ext; simp [key, one]
  refine ⟨q, by ext; simp [key], o, fun _ _ l r h => (key ..).2 ((pow_dvd_pow _ l).trans ((key ..).1 h)), fun m r => ?_, fun m r u h => ?_, fun m r h => ?_⟩
  · rw [key, key, pow_succ', map_mul, mul_dvd_mul_iff_left ir.ne_zero]
  · rw [key, key, map_mul]; exact (un h).dvd_mul_left.1
  · obtain ⟨u, h, s, k⟩ := (sat_sup q).1 (c m (o.le h))
    exact ⟨u, h, s, (key ..).2 (a k)⟩

end ArtinAllFields.EF.RankInduction₂.Ex.ExchangeJoin
