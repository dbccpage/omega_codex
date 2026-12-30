import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.TensorIrreducible
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.ChebotarevElement
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial

noncomputable section
namespace PolarisedDeformation
namespace ha
variable {l : ℕ} [Fact l.Prime]

lemma big_of {a : ℕ} {L : Fld} {ρ : Rep a (kl l)} (hl2 : l = 2 → ∀ z : Qb, z ^ 2 = -1 → z ∈ L)
    (irr : Irr (Gal L ⊓ Gal (cyc l)) ρ) (as : TameTaylorWilesSystems.IsAdequateSpanning (ρ '' ((Gal L ⊓ Gal (cyc l) : Subgroup G) : Set G))) :
    Big L ρ := by
  obtain ⟨_, _, _, ad, _⟩ := as
  exact ⟨irr, ad, hl2⟩

lemma tyx {ι : Ql l ≃+* ℂ} {L : Fld} {P : Ideal Zb} {n t : ℕ} {ρ : Rep n (Ol l)}
    (ty : TyG ι L P ρ t) (n2 : 2 ≤ n) : ∃ g ∈ (Gal L ⊓ Gal (cyc l) : Subgroup G),
      red ρ g ∉ Subgroup.center _ := by
  obtain ⟨tp, -, tl, hP, hl, ϑ, T, -, hto, tI⟩ := ty
  obtain ⟨g, hg, hgo⟩ := T.2.2.2
  exact ⟨g, Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hg).2, x_cyc hP hl (Subgroup.mem_inf.1 hg).1⟩,
    residual_inertia_not_mem_center tI n2 tp tl.symm hto hg hgo⟩

lemma tyN {ι : Ql l ≃+* ℂ} {L : Fld} (fd : FiniteDimensional ℚ L) {P : Ideal Zb} {n t : ℕ}
    {ρ : Rep n (Ol l)} (ty : TyG ι L P ρ t) : ∀ p : ℕ, p.Prime → (p : Zb) ∈ P →
      t.Coprime p ∧ ∀ h ∈ Ine P ⊓ Gal L, red ρ (h ^ t) = 1 := by
  obtain ⟨tp, -, tl, hP, hl, ϑ, T, tc, hto, tI⟩ := ty
  intro p hp hpP
  refine ⟨Nat.Coprime.coprime_dvd_right (prime_dvd_residue_card fd hP hp hpP) tc, fun h hh => ?_⟩
  exact triv_pow tI T.1 (Subgroup.pow_mem _ hh _) (by rw [T.1.pow hh]; exact T.2.2.1 h hh)

theorem tnW {c : ℕ} {L M Mt L₂ : Fld} [NumberField M] {σ : Fin c → G} {ι : Ql l ≃+* ℂ} {e : ℕ}
    {w : Fin c → ℤ} {D : Set (Ideal Zb)} {θ : G → (Ol l)ˣ} {W : Rep c (Ol l)} {χ : AutomorphicRepresentationsGL.Cusp M (Fin 1)}
    (har : HarrisFields c L M Mt L₂ σ) (fil : Fil L M Mt L₂ σ ι e w D θ W χ) (imw : ImW L (red W))
    (dv : IsSplitPlaceSetAwayFromEll l L D) {P : Ideal Zb} (hPD : P ∈ D) (fd : FiniteDimensional ℚ L) {n t : ℕ}
    {ρ : Rep n (Ol l)} (hρ : IsRep (Gal L) ρ) (n3 : 3 ≤ n) (no : Odd n) (ty : TyG ι L P ρ t)
    (him0 : ImageBigOrPrimeToEll L (red ρ))
    (norms_le_uniformBound : l ∣ c → TameTaylorWilesSystems.IsBigSimpleModCentre (red ρ '' ((Gal L ⊓ Gal (cyc l) : Subgroup G) : Set G)))
    (irrMt : Irr (Gal Mt ⊓ Gal (cyc l)) (red ρ)) :
    Irr (Gal L ⊓ Gal (cyc l)) (red (tn ρ W)) ∧
      TameTaylorWilesSystems.IsAdequateSpanning (red (tn ρ W) '' ((Gal L ⊓ Gal (cyc l) : Subgroup G) : Set G)) := by
  set H₀ : Subgroup G := Gal L ⊓ Gal (cyc l)
  have homr : IsHom H₀ (red ρ) := hρ.1.red.mono inf_le_left
  have homW : IsHom H₀ (red W) := fil.rep.1.red.mono inf_le_left
  have irrW : Irr H₀ (red W) := (TameTaylorWilesSystems.adAll.2.1 c l _).2.1 H₀ (red W) rfl imw.1
  have c0 : 0 < c := har.odd.pos
  obtain ⟨Uw, hUs, memw, fw⟩ := imw.2
  by_cases big : TameTaylorWilesSystems.IsBigSimpleModCentre (red ρ '' (H₀ : Set G))
  · have := hUs
    obtain ⟨g0, hg0, nc0⟩ := tyx ty (by omega)
    have := TameTaylorWilesSystems.adAll.1 n c l H₀ H₀ (red ρ) (red W) n3 no homr homW big imw.1 le_rfl
      (fun g hg h hh => H₀.mul_mem (H₀.mul_mem hg hh) (H₀.inv_mem hg)) ⟨g0, hg0, nc0⟩
      ⟨Uw, hUs, fun h hh => memw h (Subgroup.mem_inf.1 hh).1⟩
    rw [show red (tn ρ W) = TameTaylorWilesSystems.kroneckerRep₃ (red ρ) (red W) from funext (red_tensor_eq_kroneckerGLUnequalRank ρ W)]
    exact ⟨this.2, this.1⟩
  have hc : ¬ l ∣ c := fun h => big (norms_le_uniformBound h)
  obtain ⟨Ur, -, ndr, memr⟩ := him0.resolve_left big
  obtain ⟨-, ndw⟩ := fw hc
  have hN : ∀ p : ℕ, p.Prime → (p : Zb) ∈ P →
      ∃ N, N.Coprime p ∧ ∀ h ∈ Ine P ⊓ Gal L, red ρ (h ^ N) = 1 := fun p hp hpP =>
    ⟨t, tyN fd ty p hp hpP⟩
  have irrT := residual_tensor_induced_irreducible har fil dv hPD hN irrMt irrW
  obtain ⟨R, ndR, memR⟩ := exists_kronecker_subgroup_not_dvd_card Ur Uw ndr ndw
  refine ⟨irrT, as_prime (residual_tensor_isHom homr homW) irrT (Nat.mul_pos (by omega) c0) R ndR fun g hg => ?_⟩
  rw [red_tensor_eq_kroneckerGLUnequalRank]
  exact memR _ (memr g (Subgroup.mem_inf.1 hg).1) _ (memw g (Subgroup.mem_inf.1 hg).1)

end ha
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial

noncomputable section
namespace PolarisedDeformation
namespace ha
variable {l : ℕ} [Fact l.Prime] {m m' c : ℕ}

theorem tri_core {L : Fld} {ρ1 : Rep m (Ol l)} {ρ2 : Rep m' (Ol l)} {W : Rep c (Ol l)}
    (m3 : 3 ≤ m) (mo : Odd m)
    (h1 : IsHom (Gal L ⊓ Gal (cyc l)) (red ρ1)) (h2 : IsHom (Gal L ⊓ Gal (cyc l)) (red ρ2))
    (hW : IsHom (Gal L ⊓ Gal (cyc l)) (red W))
    (big : TameTaylorWilesSystems.IsBigSimpleModCentre (red ρ1 '' ((Gal L ⊓ Gal (cyc l) : Subgroup G) : Set G)))
    (asu : TameTaylorWilesSystems.IsAdequateSpanning (red (tn ρ2 W) '' ((Gal L ⊓ Gal (cyc l) : Subgroup G) : Set G)))
    {y : G} (hy : y ∈ (Gal L ⊓ Gal (cyc l) : Subgroup G)) (hy1 : red ρ2 y = 1)
    (hy2 : red ρ1 y ∉ Subgroup.center _) {Uw : Subgroup (GL (Fin c) (kl l))}
    (hUs : Group.IsSolvable Uw) (memw : ∀ g ∈ Gal L, red W g ∈ Uw) :
    TameTaylorWilesSystems.IsAdequateSpanning (TameTaylorWilesSystems.kroneckerRep₃ (red ρ1) (red (tn ρ2 W)) '' ((Gal L ⊓ Gal (cyc l) : Subgroup G) : Set G)) ∧
      Irr (Gal L ⊓ Gal (cyc l)) (TameTaylorWilesSystems.kroneckerRep₃ (red ρ1) (red (tn ρ2 W))) := by
  set H₀ : Subgroup G := Gal L ⊓ Gal (cyc l)
  let K : Subgroup G :=
    { carrier := {g | g ∈ H₀ ∧ red ρ2 g = 1}
      mul_mem' := fun {a b} ha hb => ⟨H₀.mul_mem ha.1 hb.1, by rw [h2 _ ha.1 _ hb.1, ha.2, hb.2, one_mul]⟩
      one_mem' := ⟨H₀.one_mem, h2.one⟩
      inv_mem' := fun {a} ha => ⟨H₀.inv_mem ha.1, by rw [h2.inv ha.1, ha.2, inv_one]⟩ }
  let φ : GL (Fin c) (kl l) →* GL (Fin (m' * c)) (kl l) :=
    { toFun := fun b => TameTaylorWilesSystems.kroneckerGLUnequalRank 1 b
      map_one' := kroneckerGLUnequalRank_one
      map_mul' := fun a b => by rw [← kroneckerGLUnequalRank_mul, one_mul] }
  have := hUs
  have solv : Group.IsSolvable (Uw.map φ) := Group.isSolvable_of_surjective (φ.subgroupMap_surjective Uw)
  exact TameTaylorWilesSystems.adAll.1 m (m' * c) l H₀ K (red ρ1) (red (tn ρ2 W)) m3 mo h1 (residual_tensor_isHom h2 hW) big asu
    (fun g hg => hg.1)
    (fun g hg h hh => ⟨H₀.mul_mem (H₀.mul_mem hg hh.1) (H₀.inv_mem hg), by
      rw [h2 _ (H₀.mul_mem hg hh.1) _ (H₀.inv_mem hg), h2 _ hg _ hh.1, hh.2, mul_one,
        h2.inv hg, mul_inv_cancel]⟩)
    ⟨y, ⟨hy, hy1⟩, hy2⟩
    ⟨Uw.map φ, solv, fun h hh => by
      rw [red_tensor_eq_kroneckerGLUnequalRank, hh.2]
      exact ⟨red W h, memw h (Subgroup.mem_inf.1 hh.1).1, rfl⟩⟩

def finMulAssocEquiv (m m' c : ℕ) : Fin (m * m' * c) ≃ Fin (m * (m' * c)) :=
  (ee (m * m') c).symm.trans ((((ee m m').symm).prodCongr (Equiv.refl (Fin c))).trans
    ((Equiv.prodAssoc (Fin m) (Fin m') (Fin c)).trans
      (((Equiv.refl (Fin m)).prodCongr (ee m' c)).trans (ee m (m' * c)))))

def as2 (m m' c : ℕ) : Fin (m * m' * c) ≃ Fin (m' * (m * c)) :=
  (ee (m * m') c).symm.trans ((((ee m m').symm.trans (Equiv.prodComm _ _)).prodCongr
    (Equiv.refl (Fin c))).trans ((Equiv.prodAssoc (Fin m') (Fin m) (Fin c)).trans
      (((Equiv.refl (Fin m')).prodCongr (ee m c)).trans (ee m' (m * c)))))

lemma assoc1 (r : Rep m (Ol l)) (r' : Rep m' (Ol l)) (W : Rep c (Ol l)) (g : G) (i j) :
    (red (tn (tn r r') W) g).val i j =
      (TameTaylorWilesSystems.kroneckerRep₃ (red r) (red (tn r' W)) g).val ((finMulAssocEquiv m m' c).symm.symm i) ((finMulAssocEquiv m m' c).symm.symm j) := by
  simp only [Equiv.symm_symm, TameTaylorWilesSystems.kroneckerRep₃, red_tensor_eq_kroneckerGLUnequalRank, kroneckerGLUnequalRank_val, finMulAssocEquiv, Equiv.trans_apply,
    Equiv.symm_apply_apply, Equiv.prodCongr_apply, Equiv.prodAssoc_apply, Prod.map, Equiv.refl_apply]
  ring

lemma assoc2 (r : Rep m (Ol l)) (r' : Rep m' (Ol l)) (W : Rep c (Ol l)) (g : G) (i j) :
    (red (tn (tn r r') W) g).val i j =
      (TameTaylorWilesSystems.kroneckerRep₃ (red r') (red (tn r W)) g).val ((as2 m m' c).symm.symm i) ((as2 m m' c).symm.symm j) := by
  simp only [Equiv.symm_symm, TameTaylorWilesSystems.kroneckerRep₃, red_tensor_eq_kroneckerGLUnequalRank, kroneckerGLUnequalRank_val, as2, Equiv.trans_apply,
    Equiv.symm_apply_apply, Equiv.prodCongr_apply, Equiv.prodAssoc_apply, Prod.map, Equiv.refl_apply,
    Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  ring

end ha
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial

noncomputable section
namespace PolarisedDeformation

theorem H.adequate₂ : H.TensorAdequacy := by
  intro l m c _ L M Mt L₂ _ σ ι e w D θ W χ r P t hm m2 hl2 fd hr ty him0
  have m3 : 3 ≤ m := by have := hm.two_le; omega
  have mo : Odd m := hm.odd_of_ne_two m2
  have homr : IsHom (Gal L ⊓ Gal (cyc l)) (red r) := hr.1.red.mono inf_le_left
  have ty0 := ty
  refine ⟨fun irr => ha.big_of hl2 irr ?_, fun har fil imw dv hPD tyM norms_le_uniformBound => ⟨fun irrMt => ?_, ?_⟩⟩
  · rcases him0 with big | ⟨U, -, nd, mem⟩
    · exact ((TameTaylorWilesSystems.adAll.2.1 m l _).1 big).2 m3 mo
    · exact ha.as_prime homr irr hm.pos U nd fun g hg => mem g (Subgroup.mem_inf.1 hg).1
  · obtain ⟨i, a⟩ := ha.tnW har fil imw dv hPD fd hr m3 mo ty him0 norms_le_uniformBound irrMt
    exact ha.big_of hl2 i a
  intro m' t' r' hm' m2' mm' hr' ty' tyM' him0' hbig' irrMt2
  have m3' : 3 ≤ m' := by have := hm'.two_le; omega
  have mo' : Odd m' := hm'.odd_of_ne_two m2'
  have ty0' := ty'
  have homr' : IsHom (Gal L ⊓ Gal (cyc l)) (red r') := hr'.1.red.mono inf_le_left
  have homW : IsHom (Gal L ⊓ Gal (cyc l)) (red W) := fil.rep.1.red.mono inf_le_left
  have irrW : Irr (Gal L ⊓ Gal (cyc l)) (red W) :=
    (TameTaylorWilesSystems.adAll.2.1 c l _).2.1 (Gal L ⊓ Gal (cyc l)) (red W) rfl imw.1
  have c0 : 0 < c := har.odd.pos
  obtain ⟨Uw, hUs, memw, fw⟩ := imw.2
  have irr2 := irrMt2
  rw [show red (tn r r') = fun g => TameTaylorWilesSystems.kroneckerGLUnequalRank (red r g) (red r' g) from funext (ha.red_tensor_eq_kroneckerGLUnequalRank r r')] at irr2
  have irrMr' : Irr (Gal Mt ⊓ Gal (cyc l)) (red r') := ha.irr_right hm.pos irr2
  have irrMr : Irr (Gal Mt ⊓ Gal (cyc l)) (red r) := ha.irr_right hm'.pos (ha.irr_swap irr2)
  obtain ⟨tp, -, tl, hP, hl, ϑ, T, -, hto, tI⟩ := ty
  obtain ⟨tp', -, tl2, -, -, ϑ', T', -, hto', tI'⟩ := ty'
  have tt : t ≠ t' := fun e => mm' (hto.symm.trans (by rw [e]; exact hto'))
  have cop : t.Coprime t' := (Nat.coprime_primes tp tp').2 tt
  obtain ⟨g0, hg0, hg0o⟩ := T.2.2.2
  obtain ⟨g1, hg1, hg1o⟩ := T'.2.2.2
  have a0 : g0 ^ t' ∈ (Ine P ⊓ Gal L : Subgroup G) := Subgroup.pow_mem _ hg0 _
  have a1 : g1 ^ t ∈ (Ine P ⊓ Gal L : Subgroup G) := Subgroup.pow_mem _ hg1 _
  have hx : g0 ^ t' * g1 ^ t ∈ (Ine P ⊓ Gal L : Subgroup G) := Subgroup.mul_mem _ a0 a1
  have hxo : orderOf (ϑ (g0 ^ t' * g1 ^ t)) = t := by
    rw [T.1 _ a0 _ a1, T.1.pow hg0, T.1.pow hg1, T.2.2.1 g1 hg1, mul_one,
      Nat.Coprime.orderOf_pow (by rw [hg0o]; exact cop), hg0o]
  have hxo' : orderOf (ϑ' (g0 ^ t' * g1 ^ t)) = t' := by
    rw [T'.1 _ a0 _ a1, T'.1.pow hg0, T'.1.pow hg1, T'.2.2.1 g0 hg0, one_mul,
      Nat.Coprime.orderOf_pow (by rw [hg1o]; exact cop.symm), hg1o]
  set x := g0 ^ t' * g1 ^ t
  have hxH : ∀ n : ℕ, x ^ n ∈ (Gal L ⊓ Gal (cyc l) : Subgroup G) := fun n =>
    Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 (Subgroup.pow_mem _ hx n)).2,
      ha.x_cyc hP hl (Subgroup.mem_inf.1 (Subgroup.pow_mem _ hx n)).1⟩
  by_cases big : TameTaylorWilesSystems.IsBigSimpleModCentre (red r '' ((Gal L ⊓ Gal (cyc l) : Subgroup G) : Set G))
  · have asu := (ha.tnW har fil imw dv hPD fd hr' m3' mo' ty0' him0' hbig' irrMr').2
    obtain ⟨as, irr⟩ := ha.tri_core m3 mo homr homr' homW big asu (hxH t')
      (ha.triv_pow tI' T'.1 (Subgroup.pow_mem _ hx _) (by rw [T'.1.pow hx, ← hxo', pow_orderOf_eq_one]))
      (ha.residual_inertia_not_mem_center tI (by omega) tp tl.symm hto (Subgroup.pow_mem _ hx _)
        (by rw [T.1.pow hx, Nat.Coprime.orderOf_pow (by rw [hxo]; exact cop), hxo])) hUs memw
    exact ha.big_of hl2 (ha.irr_transfer (ha.finMulAssocEquiv m m' c).symm (ha.assoc1 r r' W) irr)
      (ha.as_transfer (ha.finMulAssocEquiv m m' c).symm (ha.assoc1 r r' W) as)
  by_cases big' : TameTaylorWilesSystems.IsBigSimpleModCentre (red r' '' ((Gal L ⊓ Gal (cyc l) : Subgroup G) : Set G))
  · have asu := (ha.tnW har fil imw dv hPD fd hr m3 mo ty0 him0 norms_le_uniformBound irrMr).2
    obtain ⟨as, irr⟩ := ha.tri_core m3' mo' homr' homr homW big' asu (hxH t)
      (ha.triv_pow tI T.1 (Subgroup.pow_mem _ hx _) (by rw [T.1.pow hx, ← hxo, pow_orderOf_eq_one]))
      (ha.residual_inertia_not_mem_center tI' (by omega) tp' tl2.symm hto' (Subgroup.pow_mem _ hx _)
        (by rw [T'.1.pow hx, Nat.Coprime.orderOf_pow (by rw [hxo']; exact cop.symm), hxo'])) hUs memw
    exact ha.big_of hl2 (ha.irr_transfer (ha.as2 m m' c).symm (ha.assoc2 r r' W) irr)
      (ha.as_transfer (ha.as2 m m' c).symm (ha.assoc2 r r' W) as)
  have hc : ¬ l ∣ c := fun h => big (norms_le_uniformBound h)
  obtain ⟨Ur, -, ndr, memr⟩ := him0.resolve_left big
  obtain ⟨Ur', -, ndr', memr'⟩ := him0'.resolve_left big'
  obtain ⟨-, ndw⟩ := fw hc
  have hN : ∀ p : ℕ, p.Prime → (p : Zb) ∈ P →
      ∃ N, N.Coprime p ∧ ∀ h ∈ Ine P ⊓ Gal L, red (tn r r') (h ^ N) = 1 := fun p hp hpP => by
    obtain ⟨c1, e1⟩ := ha.tyN fd ty0 p hp hpP
    obtain ⟨c2, e2⟩ := ha.tyN fd ty0' p hp hpP
    refine ⟨t * t', Nat.Coprime.mul_left c1 c2, fun h hh => ?_⟩
    have hL : h ∈ Gal L := (Subgroup.mem_inf.1 hh).2
    have e1' : red r (h ^ (t * t')) = 1 := by
      rw [pow_mul, hr.1.red.pow (pow_mem hL _), e1 h hh, one_pow]
    have e2' : red r' (h ^ (t * t')) = 1 := by
      rw [mul_comm, pow_mul, hr'.1.red.pow (pow_mem hL _), e2 h hh, one_pow]
    rw [ha.red_tensor_eq_kroneckerGLUnequalRank, e1', e2', ha.kroneckerGLUnequalRank_one]
  have irrT := ha.residual_tensor_induced_irreducible har fil dv hPD hN irrMt2 irrW
  obtain ⟨R1, nd1, mem1⟩ := ha.exists_kronecker_subgroup_not_dvd_card Ur Ur' ndr ndr'
  obtain ⟨R, ndR, memR⟩ := ha.exists_kronecker_subgroup_not_dvd_card R1 Uw nd1 ndw
  refine ha.big_of hl2 irrT (ha.as_prime (ha.residual_tensor_isHom (ha.residual_tensor_isHom homr homr') homW) irrT
    (Nat.mul_pos (Nat.mul_pos hm.pos hm'.pos) c0) R ndR fun g hg => ?_)
  have hL := (Subgroup.mem_inf.1 hg).1
  rw [ha.red_tensor_eq_kroneckerGLUnequalRank, ha.red_tensor_eq_kroneckerGLUnequalRank]
  exact memR _ (mem1 _ (memr g hL) _ (memr' g hL)) _ (memw g hL)

end PolarisedDeformation
end
end
