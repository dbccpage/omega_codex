import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MetabelianQuotients.Statements

noncomputable section
namespace ProPGrothendieck.MetabelianQuotients
open AbsoluteGrothendieck IntermediateField
variable {k k' G : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field k'] [CharZero k'] [IsAlgClosed k'] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
theorem af_mem_fixedField_of_normal (T : BranchedGaloisCover k G) {N : Subgroup G} (hN : N.Normal) (d : G) {z : T.KK} (hz : z ∈ fx k T.af N) : T.af d z ∈ fx k T.af N := by
  rw [(ga_holds₂ k G T).1] at hz ⊢
  intro n hn
  conv_rhs => rw [← hz _ (hN.conj_mem' n hn d)]
  rw [← branchedGaloisCover_action_mul, ← branchedGaloisCover_action_mul]; simp [mul_assoc]
theorem exists_constant_extension_fixedField {ι : k →+* k'} {T : BranchedGaloisCover k G} {U : BranchedGaloisCover k' G} {J : T.KK →+* U.KK} (e : T.Ext ι U J) (N : Subgroup G) :
    ∃ I : fx k T.af N →+* fx k' U.af N, Cx ι I ∧ ∀ z, (I z).1 = J z.1 := by
  have c := kex_holds k k' G ι T U J e
  rw [(constantExtensionFixedField_holds k k' G ι _ _ J c T.af U.af T.lin U.lin.1 e.eqv).2 N]
  exact (constantExtension_subfield k k' ι _ _ J c _).2
theorem map_mem_fixedField_of_ext {ι : k →+* k'} {T : BranchedGaloisCover k G} {U : BranchedGaloisCover k' G} {J : T.KK →+* U.KK} (e : T.Ext ι U J) {N : Subgroup G}
    {z : T.KK} (hz : z ∈ fx k T.af N) : J z ∈ fx k' U.af N := by
  rw [(ga_holds₂ k G T).1] at hz
  rw [(ga_holds₂ k' G U).1]
  intro d hd
  rw [← e.eqv, hz d hd]
theorem exists_equivariant_extension_along_constants {ι : k →+* k'} {T T' : BranchedGaloisCover k G} {U U' : BranchedGaloisCover k' G} {J : T.KK →+* U.KK} {J' : T'.KK →+* U'.KK}
    (e : T.Ext ι U J) (e' : T'.Ext ι U' J') {N : Subgroup G} (hN : N.Normal) {θ : fx k T'.af N →ₐ[k] T.KK} (h : IsEquivariantOnFixedField k G T T' N θ) :
    ∃ θ' : fx k' U'.af N →ₐ[k'] U.KK, IsEquivariantOnFixedField k' G U U' N θ' ∧
      ∀ (z : fx k T'.af N) (z' : fx k' U'.af N), (z' : U'.KK) = J' z → θ' z' = J (θ z) := by
  obtain ⟨I, c, hI⟩ := exists_constant_extension_fixedField e' N
  obtain ⟨t, ⟨t1, t2⟩, tu⟩ := constantExtension_map k k' ι _ _ J (kex_holds k k' G ι T U J e) ι _ _ I c rfl (θ : _ →+* T.KK)
    (RingEquiv.refl k) (RingEquiv.refl k') θ.commutes (fun _ => rfl)
  refine ⟨⟨t, t2⟩, fun d z z' hz => ?_, fun z z' hz => ?_⟩
  · obtain ⟨r, hr⟩ := th_fac ((U'.af d : U'.KK →+* U'.KK).comp (algebraMap (fx k' U'.af N) U'.KK))
      (algebraMap (fx k' U'.af N) U'.KK) fun y => ⟨⟨_, af_mem_fixedField_of_normal U' hN d y.2⟩, rfl⟩
    replace hr : ∀ y, (r y).1 = U'.af d y.1 := hr
    have := tu (((U.af d⁻¹ : U.KK →+* U.KK).comp t).comp r) ⟨fun y => by
      have : r (I y) = I ⟨_, af_mem_fixedField_of_normal T' hN d y.2⟩ := Subtype.ext (by rw [hr, hI, hI, e'.eqv])
      show U.af d⁻¹ (t (r (I y))) = J (θ y)
      rw [this, t1]
      show U.af d⁻¹ (J (θ _)) = _
      rw [h d y ⟨_, af_mem_fixedField_of_normal T' hN d y.2⟩ rfl, e.eqv, ← branchedGaloisCover_action_mul]; simp, fun c => by
      have : r (algebraMap k' _ c) = algebraMap k' _ c := Subtype.ext (by rw [hr]; exact U'.lin.1 d c)
      show U.af d⁻¹ (t (r _)) = _
      rw [this, t2, U.lin.1]⟩
    have h2 : U.af d⁻¹ (t (r z)) = t z := DFunLike.congr_fun this z
    have h3 : z' = r z := Subtype.ext (by rw [hr, hz])
    show t z' = U.af d (t z)
    rw [← h2, ← branchedGaloisCover_action_mul, h3]; simp
  · have h3 : z' = I z := Subtype.ext (by rw [hI, hz])
    rw [h3]; exact t1 z
end ProPGrothendieck.MetabelianQuotients
