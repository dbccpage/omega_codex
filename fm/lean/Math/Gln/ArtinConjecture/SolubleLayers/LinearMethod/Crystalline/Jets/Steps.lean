import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Setting
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LimitFieldLemmas
import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.Local.GrunwaldWangLayers
noncomputable section
namespace ArtinSoluble.L.Crys.CrystallineJets
variable {p : ℕ} [hp : Fact p.Prime] {K : LimitField p} {S : Set (Place p)} {g x : 𝔾 p}

theorem exists_frob (hS : IsPrimeSet K S) (hg : g ∈ K) : ∃ x, (∃ q ∉ S, g * x ∈ q.D) ∧ toAbsoluteGalois p x = 1 ∧
    ∀ K' ≤ K, IsFixedField K'.toSubgroup → ∀ a ∈ K, a * x * a⁻¹ ∈ ramKer K' S := by
  have c : {K' | K' ≤ K ∧ IsFixedField K'.toSubgroup}.Countable :=
    ((GQ.countable_open.image (Subgroup.comap (toAbsoluteGalois p).toMonoidHom)).preimage OpenSubgroup.toSubgroup_injective).mono fun _ h =>
      R.Setting.Aux.exists_comap h.2
  obtain ⟨q, ov, -, -, n, -, -, e, h⟩ := chebotarev hS hg (c.biUnion fun K' h => Cheb.countable_unramOutside (K := K') (hS.mono h.1))
  refine ⟨g⁻¹ * q.φ, ⟨q.w, by simpa using n 1, by simpa using ov.isFrob.mem_D⟩, by simp [e], fun K' le fix a ha =>
    (ProfiniteGrp.closedSubgroup_eq_sInf_open ⟨_, isClosed_ramKer K'.toSubgroup S⟩).ge (Subgroup.mem_sInf.2 fun U hU => ?_)⟩
  let f (L : LimitField p) : LimitField p := L.comap (MulAut.conj a).toMonoidHom (IsTopologicalGroup.continuous_conj a)
  exact (h (f ⟨U, hU.1⟩) (Set.mem_biUnion (x := f K')
    ⟨fun y m => (mul_mem_cancel_left ha).1 ((mul_mem_cancel_right (inv_mem ha)).1 (le m)), fun y e => fix (a * y * a⁻¹) (by simp [e])⟩
    fun w hw y m => hU.2 (I_le_ramKer _ (mt (hS.stable.smul_mem_iff ha).1 hw) ⟨Place.conj_mem_I_smul.2 m.1, m.2⟩))).2

theorem good_up {D D' : R.Setting p} (le : D'.K ≤ D.K) (c : D'.c * D.c⁻¹ ∈ D.K) (m : g ∈ D'.K) (h : D.IsNontrivialInGamma g) : D'.IsNontrivialInGamma g := by
  refine ⟨m, fun e => h.2 (toTor_eq_one.2 fun l ⟨cont, mul, unr, anti⟩ => ?_)⟩
  let i : D'.GK →* D.GK := Subgroup.inclusion le
  refine toTor_eq_one.1 e (fun g => l (i g))
    ⟨cont.comp (continuous_inclusion le), fun a b => mul (i a) (i b), fun w a g => unr w a (i g), fun a b e => ?_⟩
  have : i b * ⟨_, c⟩ = ⟨_, c⟩ * D.cK (i a) := Subtype.ext (by simp [i, e, mul_assoc])
  replace this := congrArg l this
  rw [mul, mul, anti (i a) (D.cK (i a)) rfl] at this
  linear_combination this

theorem good_mul {D : R.Setting p} (h : D.IsNontrivialInGamma g) (m : x ∈ ramKer D.K D.pR) : D.IsNontrivialInGamma (g * x) := by
  lift x to D.GK using ramKer_le _ _ m
  have : D.toΓ x = 1 := by
    have : toCl _ D.pR x = 1 := by rw [← cl_eq_one_of_mem_ramKer m, cl, dif_pos x.2]
    rw [← D.clToΓ_toCl (S := D.pR) Set.subset_union_left, this, map_one]
  exact ⟨_, show D.toΓ (⟨g, h.1⟩ * x) ≠ 1 by rw [map_mul, this, mul_one]; exact h.2⟩

theorem isLoc (B : Base p) (g : 𝔾 p) : D.IsLoc (B.place g) (B.dec g) :=
  ⟨⟨B.j.comp (toAbsoluteGalois p g : Qb →+* Qb), fun s x => by
    obtain ⟨t, e, h⟩ := B.dec₀_spec s
    simp [B.dec_apply, e, h]⟩, B.dec_injective g, Set.ext fun _ => B.mem_D.symm⟩

theorem exists_step (S : Setting p) {C : Type} [NormedField C] [IsAlgClosed C] [CharZero C] (μ : (S.B.fld S.K g).fixingSubgroup →ₜ* Cˣ)
    (ord : ∀ s, μ s ^ p = 1) {s} (ne : μ s ≠ 1) : ∃ F', D.IsStep S.F F' ∧ ∀ K', K' = S.K ⊓ F' →
      IsGaloisExt S.K.toSubgroup K' ∧ K'.toSubgroup.relIndex S.K = p ∧ (∀ s, μ s = 1 ↔ S.B.dec g s ∈ K') ∧ (S.B.pr K' g).emb = (S.B.pr S.K g).emb := by
  let e : rootsOfUnity p C ≃* Multiplicative (ZMod p) := mulEquivOfPrimeCardEq (p := p) (HasEnoughRootsOfUnity.natCard_rootsOfUnity _ p) (by simp)
  obtain ⟨f, hf, o⟩ : ∃ f : (S.B.fld S.K g).fixingSubgroup →* Multiplicative (ZMod p), (∀ s, f s = 1 ↔ μ s = 1) ∧ IsOpen (SetLike.coe f.ker) :=
    ⟨e.toMonoidHom.comp (μ.toMonoidHom.codRestrict _ ord), fun s => e.map_eq_one_iff.trans Subtype.ext_iff,
      (isOpen_discrete {z | e z = 1}).preimage (μ.continuous.subtype_mk ord)⟩
  have fF : IsFixedField S.F.toSubgroup := fun g h => S.K_le_F (S.K_fixed g h)
  obtain ⟨ξ, oξ, fix, hξ⟩ := D.Local.exists_global (isLoc S.B g) fF (fun s => by
    rw [S.B.fixingSubgroup_fld]; exact ⟨(S.K_le_F ·), fun h => S.K1_le_K (S.K1_split _ (S.B.place_mem g) ⟨S.B.mem_D.2 ⟨s, rfl⟩, h⟩)⟩) f o
  let F' : LimitField p := ⟨ξ.ker.map (Subgroup.subtype _), S.F.isOpen.isOpenMap_subtype_val _ oξ⟩
  have m : ∀ x : S.F.toSubgroup, x.1 ∈ F' ↔ ξ x = 1 := fun x => Subgroup.mem_map_iff_mem (Subgroup.subtype_injective _)
  replace ne : f s ≠ 1 := mt (hf _).1 ne
  have st : D.IsStep S.F F' := ⟨⟨Subgroup.map_subtype_le _, by rintro g hg _ ⟨x, hx, rfl⟩; exact ⟨_, ξ.normal_ker.conj_mem x hx ⟨g, hg⟩, rfl⟩⟩,
    (congrArg Subgroup.index (Subgroup.ext m)).trans (D.Local.index_ker ξ ((hξ s).trans_ne ne)), fun g hg => (m ⟨g, fF g hg⟩).2 (fix _ hg)⟩
  obtain ⟨χ, mχ, hχ⟩ : ∃ χ : S.GK →* Multiplicative (ZMod p), (∀ x : S.GK, x.1 ∈ S.K ⊓ F' ↔ χ x = 1) ∧ ∀ s, χ (S.B.loc S.K g s) = f s :=
    ⟨ξ.comp (Subgroup.inclusion S.K_le_F), fun x => (and_iff_right x.2).trans (m ⟨x, S.K_le_F x.2⟩), hξ⟩
  refine ⟨F', st, ?_⟩
  rintro _ rfl
  refine ⟨⟨fun _ h => h.1, fun a ha x h => ⟨S.conj_mem_K (S.K_le_F ha) h.1, st.galois.2 a (S.K_le_F ha) x h.2⟩⟩,
    (congrArg Subgroup.index (Subgroup.ext mχ)).trans (D.Local.index_ker χ ((hχ s).trans_ne ne)), fun s => by rw [← hf, ← hχ, ← mχ]; rfl,
    congrArg Classical.epsilon (funext fun a => propext (and_congr_right' ?_))⟩
  rw [eq_comm, S.B.pr_eq_iff_exists_mul, eq_comm, S.B.pr_eq_iff_exists_mul]
  refine ⟨fun ⟨t, x, h, e⟩ => ⟨t, x, h.1, e⟩, fun ⟨t, x, h, e⟩ => ?_⟩
  obtain ⟨u, hu⟩ : ∃ u, f u = χ ⟨x, h⟩ :=
    (mem_powers_of_prime_card (p := p) (by simp) ne (g' := χ ⟨x, h⟩)).elim fun n e => ⟨s ^ n, (map_pow ..).trans e⟩
  exact ⟨t * u, _, (mχ ((S.B.loc S.K g u)⁻¹ * ⟨x, h⟩)).2 (by rw [map_mul, map_inv, hχ, hu, inv_mul_cancel]), by
    change _ = _ * ((S.B.dec g u)⁻¹ * x)
    simp [e, S.B.dec_apply, mul_assoc]⟩

end ArtinSoluble.L.Crys.CrystallineJets
