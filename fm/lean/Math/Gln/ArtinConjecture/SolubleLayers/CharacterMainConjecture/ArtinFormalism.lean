import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Germ

noncomputable section
namespace ArtinSoluble.C
open Iwasawa System MatRep Finset PowerSeries

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {K L : LimitField p} {S T : Set (Place p)} {w : Place p} {W κ ι : Type}
  [CommRing W] [Field κ] [Algebra W κ] {χ ψ : K.toSubgroup →* κˣ}

theorem IsCh.orderOf_eq (h : IsCh T χ) : ∃ n, orderOf χ = p ^ n := exists_orderOf_eq_prime_pow_iff.2 h.pow_eq

theorem IsCh.orderOf_pos (h : IsCh T χ) : 0 < orderOf χ := by
  obtain ⟨n, hn⟩ := h.orderOf_eq
  exact hn ▸ pow_pos (Fact.out : p.Prime).pos n

theorem apply_pow_orderOf {G : Type} [Group G] (χ : G →* κˣ) (g : G) : χ g ^ orderOf χ = 1 := DFunLike.congr_fun (pow_orderOf_eq_one χ) g

theorem IsCh.relIndex (h : IsCh T ψ) (hL : ∀ g : K.toSubgroup, ↑g ∈ L ↔ ψ g = 1) : orderOf ψ = L.toSubgroup.relIndex K := by
  have : Finite ψ.range := h.isLocallyConstant.range_finite.to_subtype
  rw [Subgroup.relIndex, show L.toSubgroup.subgroupOf K = ψ.ker from Subgroup.ext hL, Subgroup.index_ker, ← IsCyclic.exponent_eq_card]
  refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one (MonoidHom.ext fun g =>
    congrArg Subtype.val (Monoid.pow_exponent_eq_one (⟨_, g, rfl⟩ : ψ.range)))) (Monoid.exponent_dvd_of_forall_pow_eq_one ?_)
  rintro ⟨_, g, rfl⟩; exact Subtype.ext (apply_pow_orderOf ψ g)

variable [Algebra ℤ_[p] W]

variable (κ) in
def Artin (F : ∀ (K : LimitField p) T, Iwasawa W (Cl K.toSubgroup T)) (K : LimitField p) : Prop :=
  ∀ (L : LimitField p) (hL : L.toSubgroup ≤ K.toSubgroup) T (χ ψ : K.toSubgroup →* κˣ), IsCh T χ → IsCh T ψ →
    (∀ g : K.toSubgroup, ↑g ∈ L ↔ ψ g = 1) →
    Associated (tay p (pt W T χ) (push W (Cl.map hL subset_rfl) (F L T))) (∏ i ∈ range (orderOf ψ), germ (F K) T (χ * ψ ^ i))

def graphPow {G : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] (i : ℕ) : G →ₜ* G × G :=
  .prod ⟨powMonoidHom i, continuous_pow i⟩ (.id G)

@[simp] theorem graphPow_apply {G : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] (i : ℕ) (g : G) : graphPow i g = (g ^ i, g) := rfl

variable [CA.IsCNL W] [PComplete p W] [CharZero κ]

theorem exists_common (h : IsCh T χ) (k : IsCh T ψ) :
    ∃ Φ : Iwasawa W (Cl K.toSubgroup T × Cl K.toSubgroup T) →+* (PolyFn κ (Dir p (Cl K.toSubgroup T)))⟦X⟧,
      (∀ i x, Φ (push W (graphPow i) x) = tay p (pt W T (χ * ψ ^ i)) x) ∧
      ∀ x, pt W T ψ x = 0 → Φ (push W (.inl _ _) x) = 0 := by
  have := zpFinite h.level
  obtain ⟨a, oa, ha⟩ := h.exists_lift
  obtain ⟨b, ob, hb⟩ := k.exists_lift
  obtain ⟨F, hF, e, -⟩ := exists_smooth W (b.coprod a) (OpenSubgroup.prod ⟨_, ob⟩ ⟨_, oa⟩) fun g hg => by
    simp [show b g.1 = 1 from hg.1, show a g.2 = 1 from hg.2]
  refine ⟨(PowerSeries.map (restr p κ (.snd _ _)).toRingHom).comp (tay p F), fun i x => series_ext fun l => ?_, fun x hx => series_ext fun l => ?_⟩
  · refine (hF.ev_tay (l.comp (.snd _ _)) _).trans ?_
    rw [(h.mul (k.pow i)).smooth.ev_tay, ser_push, (h.mul (k.pow i)).eq_pt (F.comp _) fun g => by simp [e, ha, hb, mul_comm]]; rfl
  · refine (hF.ev_tay (l.comp (.snd _ _)) _).trans ?_
    have : PowerSeries.C = arc W ((l.comp (.snd _ _)).comp (.inl (Cl K.toSubgroup T) _)) := ringHom_ext' (IsLocalRing.maximalIdeal _)
      (by rw [mem_max, map_natCast]; exact PComplete.mem_maximalIdeal p _) (fun g => mem_max.2 (by simpa using of_sub_one_mem (W := W) g))
      (fun a => by rw [(arcSpec _).1]) fun g => by rw [(arcSpec _).2]; simp
    rw [ser_push, k.eq_pt (F.comp _) fun g => by simp [e, hb], ser, ← this]; simp [hx]

variable (W κ) in
theorem artin_xi (hp : p ≠ 2) (hK : K ≤ E.E) : Artin κ (fun K => xi W E K) K := by
  intro L hL T χ ψ h k e
  have := zpFinite h.level
  have := zpFinite (h.level.mono hL)
  obtain ⟨Φ, hΦ, -⟩ := exists_common (W := W) h k
  have h0 : ∀ x, Φ (push W (graphPow 0) x) = tay p (pt W T χ) x := fun x => by rw [hΦ, pow_zero ψ, mul_one χ]
  let _ := Φ.toAlgebra
  let ρ := (ofChar (universalChar W K.toSubgroup T)).map (tay p (pt W T χ))
  have a := (selIdeal_eq hK h.level (push W (graphPow 0)).toRingHom (local_push _) (ρ := ρ) fun g => .trans (by simp [ρ]) (h0 _).symm).1
  have b := (selIdeal_eq (K := L) (le_trans hL hK) (h.level.mono hL) (push W ((graphPow 0).comp (Cl.map hL (subset_refl T)))).toRingHom (local_push _)
    (ρ := ρ.res hL) fun g => by
      change _ = Φ (push W _ _)
      rw [← push_push, h0]; simp [ρ]).2
  have c := fun i : ℕ => (selIdeal_eq hK h.level (push W (graphPow i)).toRingHom (local_push _)
    (ρ := ρ.twist ((Units.map (PowerSeries.C.comp (algebraMap κ _)).toMonoidHom).comp (ψ ^ i))) fun g => .trans (series_ext fun l => by
      simp only [ρ, twist_apply, Matrix.smul_apply, MatRep.map_apply, Matrix.map_apply, smul_eq_mul, map_mul, h.smooth.ev_tay, (h.mul (k.pow i)).smooth.ev_tay]
      simp [h.pt_of, (h.mul (k.pow i)).pt_of]; ring) (hΦ i _).symm).2
  have := Selmer.selIdeal_res_abelian hp (.xi hK h.level) hL (fun w hw g hg => (e ⟨g, hg.2⟩).2 (k.unr w hw _ hg.1)) a
    (PowerSeries.C.comp (algebraMap κ _)) (η := fun i : Fin (orderOf ψ) => ψ ^ i.1) (fun i j e => Fin.ext (pow_injOn_Iio_orderOf i.2 j.2 e))
    (fun i g hg => by simp [(e g).1 hg]) (by simpa using k.relIndex e)
  simp only [b, c, Ideal.prod_span_singleton, Ideal.span_singleton_eq_span_singleton] at this
  rw [← h0, push_push, prod_range]
  simp only [germ, ← hΦ]; exact this

theorem artin_of_values [IsAlgClosed κ] (k : IsCh T ψ) (s : Finset ℕ) {x y : Iwasawa W (Cl K.toSubgroup T)}
    (e : ∀ χ : K.toSubgroup →* κˣ, IsCh T χ → pt W T χ y = ∏ i ∈ s, pt W T (χ * ψ ^ i) x) (h : IsCh T χ) :
    tay p (pt W T χ) y = ∏ i ∈ s, tay p (pt W T (χ * ψ ^ i)) x := by
  have := zpFinite h.level
  obtain ⟨Φ, hΦ, h0⟩ := exists_common (W := W) h k
  let P := prodEquiv W (Cl K.toSubgroup T) (Cl K.toSubgroup T)
  have le : RingHom.ker (mapCoeff (Cl K.toSubgroup T) (pt W T ψ).toRingHom) ≤ RingHom.ker (Φ.comp P.symm.toAlgHom.toRingHom) := by
    rw [ker_mapCoeff _ (IsNoetherian.noetherian _), Ideal.map_le_iff_le_comap]
    intro x hx
    change Φ (P.symm _) = 0
    rw [← prodEquiv_push_inl, AlgEquiv.symm_apply_apply, h0 x hx]
  have : Φ (P.symm (P (push W (graphPow 0) y - ∏ i ∈ s, push W (graphPow i) x))) = 0 := le <| eq_zero_of_smooth (κ := κ) fun f ⟨U, hU⟩ => by
    let F : Iwasawa W (Cl K.toSubgroup T × Cl K.toSubgroup T) →ₐ[W] κ :=
      AlgHom.comp ⟨f.toRingHom.comp (mapCoeff _ (pt W T ψ).toRingHom), fun a => by
        rw [Iwasawa.algebraMap_apply]; simp⟩ P.toAlgHom
    have hF : ∀ g, F (of W g) = pt W T ψ (of W g.1) * f (of κ g.2) := fun g => by simp [F, P]
    obtain ⟨ν, hν, eν⟩ := Smooth.exists_isFiniteOrderClassCharacter_of_smooth h.level (f := F.comp (push W (graphPow 0))) ⟨U, fun g hg => by simp [hF, hU g hg]⟩
    change F _ = 0
    rw [map_sub, map_prod, sub_eq_zero, ← AlgHom.comp_apply, eν, e ν hν]
    refine prod_congr rfl fun i _ => DFunLike.congr_fun ((hν.mul (k.pow i)).eq_pt (F.comp (push W (graphPow i))) fun g => ?_).symm x
    simp [hF, k.pt_of, ← hν.pt_of (W := W), ← eν, mul_comm]
  rw [AlgEquiv.symm_apply_apply, map_sub, map_prod, sub_eq_zero, hΦ, pow_zero ψ, mul_one χ] at this
  simpa only [hΦ] using this

end ArtinSoluble.C
