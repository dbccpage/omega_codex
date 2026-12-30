import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.AmplenessDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Galois.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.KuriharaNumbers.GaloisSelmerDeterminant
noncomputable section
namespace ArtinSoluble.L.SliceTheory
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : R.Slice D.toR} {M : Meas X}

instance True.isCNL : CA.IsCNL X.Λbar := {}
instance True.isLocalHom : IsLocalHom (Ideal.Quotient.mk X.𝔓) := .of_surjective _ Ideal.Quotient.mk_surjective

theorem Meas.Laws.isTrue (h : M.Laws)
    (gal : ∀ b, Fam.IsGalois D X.V b fun T k t => (Fam.edge D.B D.K T).spec (Ideal.Quotient.mk X.𝔓) (M.Θ t b .K ⟨T, k.1⟩)) : M.IsTrue := by
  intro k _ x b _ e _ _ tame _
  have : CA.IsCNL (Iwasawa X.Λbar (Cl D.K.toSubgroup x.T.S)) := {}
  obtain ⟨y, hy⟩ : ∃ y : KuriharaNumbers.Rg D.B X.Λbar x.T.lv →+* k, ∀ r, y (Edge.spec _ (Ideal.Quotient.mk X.𝔓) r) = x.f r := by
    refine ⟨RingHom.liftOfSurjective _ (Edge.spec_surjective _ (Ideal.Quotient.mk X.𝔓) Ideal.Quotient.mk_surjective) ⟨x.f, ?_⟩,
      fun _ => RingHom.liftOfRightInverse_comp_apply ..⟩
    rw [Edge.ker_spec_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.map_le_iff_le_comap]
    intro a (ha : _ = _)
    rw [Ideal.mem_comap, IsScalarTower.algebraMap_apply X.Λ (Iwasawa X.Λ (Cl D.K.toSubgroup x.T.S))]
    exact (e _).symm.trans (by rw [Iwasawa.mapCoeff_algebraMap, ha, RingHom.map_zero, RingHom.map_zero])
  have hj (r : Iwasawa X.Λbar (Cl D.K.toSubgroup x.T.S)) : y (algebraMap _ _ r) = algebraMap _ k r := by
    obtain ⟨r, rfl⟩ := Iwasawa.mapCoeff_surjective (f := Ideal.Quotient.mk X.𝔓) (G := Cl D.K.toSubgroup x.T.S) Ideal.Quotient.mk_surjective r
    rw [e, ← (Edge.extends_spec _ (Ideal.Quotient.mk X.𝔓)).eq, hy]; rfl
  obtain ⟨c, ind, tr⟩ := gal b x.T.S x.T.R_subset
  replace ind := ind.map (.id _) y hj
  rw [show (Fam.edgeRep D X.V b x.T.S).map y = (D.univ X.V b x.T.S).base k from MonoidHom.ext fun _ => Matrix.ext fun _ _ => hj _] at ind
  refine ⟨_, ind, fun t ι _ _ W ℓ th hℓ => ?_⟩
  have hV := R.Slice.KuriharaSlice.isRep_branch X b x.T.lv.level.pPlaces_subset
  obtain ⟨N⟩ := Rep.nonempty_lModel (K := D.K) (W := (D.univ X.V b x.T.S).base k) ⟨th.base.odd, th.base.complex, x.T.lv.level, tame⟩
    ⟨th.base.deep, th.base.notMem, th.base.inj⟩ ((System.isRep_univRep hV x.T.lv.level).base k) hℓ
  obtain ⟨u, hu⟩ := KuriharaNumbers.Sys.Through.kuriharaNumber_eq_unit_mul_num (K := D.K) (W := (D.univ X.V b x.T.S).base k) (c := fun i => (c (t, i)).map y) th tame
    (Ideal.Quotient.mk X.𝔓) y hy (.id _) hj hV rfl (fun w hw φ hφ => by
      have n : w ∉ D.pR := fun a => hw (Set.union_subset x.T.lv.level.pPlaces_subset x.T.R_subset a)
      dsimp only [Meas.sys]
      rw [D.eulerPoly_congr (fun a => n (.inl a)) (D.isFrob_someFrob _ _ _) hφ, D.eulerPoly_map_char _ (CharP.cast_eq_zero X.Λbar p), h.H_K,
        h.H_axis w n φ hφ, MatRep.twist_apply, R.LawsAux.charpolyRev_smul]) hℓ (fun T le => by
      obtain ⟨M, c', a, b⟩ := tr T.S le (tame.mono (Set.diff_subset_diff_left le))
      exact ⟨M, _, b t, fun i => ⟨(a _).1, (KuriharaNumbers.Gal.chain_map _ y _).symm.trans (congrArg _ (a _).2)⟩⟩) N
  exact ⟨N, u, u.ne_zero, hu⟩

end ArtinSoluble.L.SliceTheory
