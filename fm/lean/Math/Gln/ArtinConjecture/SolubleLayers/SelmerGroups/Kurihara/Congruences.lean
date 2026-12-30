import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Kurihara.Main
noncomputable section
namespace ArtinSoluble.System
open Iwasawa Expansion
variable {p : ℕ} [Fact p.Prime] {K L : LimitField p} {A B ι κ : Type} [CommRing A] [CommRing B]
  {S T : Set (Place p)} {θ : System K.toSubgroup A} {Q : ι → Marked p} {f : Iwasawa A (Cl K.toSubgroup S) →+* B}

theorem exists_factor {R R' : Type} [CommRing R] [CommRing R'] [Algebra A R] [Algebra A R'] {π : R →ₐ[A] R'}
    (hπ : Function.Surjective π) (F : R →+* B) (h : RingHom.ker π ≤ RingHom.ker F) :
    ∃ F' : R' →+* B, ∀ r, F' (π r) = F r :=
  ⟨π.toRingHom.liftOfSurjective hπ ⟨F, h⟩, fun r => π.toRingHom.liftOfRightInverse_comp_apply _ _ ⟨F, h⟩ r⟩

theorem IsArc.norm {k : S ⊆ T} {F x y} (hF : IsArc Q f k F x y) (hL : L.toSubgroup ≤ K) {Q' : κ → Marked p}
    (hd : ∀ k, (Q' k).IsDeep L) (π : κ → ι) (hQ : ∀ k, ∃ g ∈ K.toSubgroup, Q' k = g • Q (π k)) :
    IsArc Q' (f.comp (push A (Cl.map hL le_rfl)).toRingHom) k (F.comp (push A (Cl.map hL le_rfl)).toRingHom)
      (x ∘ π) (y ∘ π) := by
  refine ⟨fun r => by simp [hF.const], fun a => by simp [hF.alg], fun i => ?_, fun i => ?_⟩ <;>
    obtain ⟨g, hg, e⟩ := hQ i <;>
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, push_of,
      Cl.map_cl hL _ (hd i).isTau.1.2, Cl.map_cl hL _ (hd i).isFrob.1] <;>
    simp only [e, Marked.smul_τ, Marked.smul_φ, cl_conj hg, hF.tau, hF.phi, Function.comp]

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [PComplete p A]

theorem Through.kurihara_comp (t : θ.Through S Q f) (e : κ ↪ ι) (J : Finset κ) :
    θ.kurihara S (Q ∘ e) f J = θ.kurihara S Q f (J.map e) := by
  obtain ⟨T, hT, k, hQ, u, free⟩ := t.exists_free
  obtain ⟨F, hF, hτ, -⟩ := free.exists_arc hT k f (fun i => if i ∈ J.map e then 1 else 0)
    fun i => if i ∈ J.map e then 0 else 1
  set I := (Finset.univ.map e)ᶜ with hI
  have hJ : ∀ i ∈ I, i ∉ J.map e := fun i hi h =>
    Finset.mem_compl.1 hi (Finset.map_subset_map.2 J.subset_univ h)
  have hU := isLevel_sdiff t.normRel.level hT k t.notMem I
  have kU := subset_sdiff t.normRel.level k t.notMem I
  obtain ⟨F', hF'⟩ : ∃ F' : Iwasawa A (Cl K.toSubgroup (T \ ⋃ i ∈ I, (Q i).w.prime K)) →+* PowerSeries B,
      ∀ r : Iwasawa A (Cl K.toSubgroup T),
        F' (lower K.toSubgroup A (Set.diff_subset (s := T) (t := ⋃ i ∈ I, (Q i).w.prime K)) r) = F r := by
    have h1 := lower_surjective (A := A) hT hU Set.diff_subset
    have h2 := ker_lower_le (A := A) hT t.deep I hU
    refine exists_factor h1 F (h2.trans (Ideal.span_le.2 ?_))
    rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    change F _ = 0
    rw [map_sub, hτ, if_neg (hJ i hi), cl_tau (t.deep i) (t.notMem i)]; simp
  have arc : IsArc Q f kU F' (fun i => if i ∈ J.map e then 1 else 0) fun i => if i ∈ J.map e then 0 else 1 := by
    refine ⟨fun r => ?_, fun a => by rw [← hF.alg, ← hF', AlgHom.commutes],
      fun i => by rw [← hF.tau, ← hF', lower_of], fun i => by rw [← hF.phi, ← hF', lower_of]⟩
    obtain ⟨r, rfl⟩ := lower_surjective hT hU Set.diff_subset r
    rw [hF', hF.const, push_push_map]
  have t' := t.comp e.injective
  have a := t.isKurihara.lead t hT hQ hF
  have b := t'.isKurihara.lead t' hU
    (fun j => ⟨hQ _, notMem_biUnion (v := fun i => (Q i).w) t.inj (by simp [hI])⟩)
    ⟨arc.const, arc.alg, fun j => arc.tau (e j), fun j => arc.phi (e j)⟩
  have c := (Lead.prod I (n := fun _ => 1) (c := fun i => f (θ.cofactor S (Q i)))
    (a := fun i => F' (θ.euler _ (Q i).w (Q i).φ)) fun i hi => by
      simpa only [if_neg (hJ i hi), one_mul] using arc.lead_euler (t.root i)).mul b
  have n := t.normRel.mono hU kU
  have sets : (T \ ⋃ i ∈ I, (Q i).w.prime K) \ (S ∪ ⋃ j, ((Q ∘ e) j).w.prime K) =
      T \ (S ∪ ⋃ i, (Q i).w.prime K) := by
    rw [Set.diff_diff, Set.union_left_comm]; congr 2
    ext w; simp [hI]; grind
  rw [← hF', n.lower_meas hT, Set.diff_diff_cancel_left (Set.iUnion₂_subset fun i _ => prime_subset hT.stable (hQ i)),
    n.eul_biUnion (v := fun i => (Q i).w) t.inj (fun i => (t.deep i).isFrob) I
      (fun i hi h => h.2 (Set.mem_biUnion hi (Place.mem_prime_self _ _))), map_mul, map_prod, form_indicator] at a
  rw [sets, show ∑ _i ∈ I, 1 + Fintype.card κ = Fintype.card ι by
    simpa using Finset.card_compl_add_card (Finset.univ.map e)] at c
  refine ((IsUnit.prod_univ_iff.2 t.simple).mul u).mul_left_cancel (.trans ?_ (c.unique a))
  simp only [Finset.mem_map', form_indicator]
  rw [← Finset.prod_compl_mul_prod (Finset.univ.map e), Finset.prod_map]
  simp only [mul_assoc]; rfl

theorem Through.kurihara_empty (t : θ.Through S Q f) : θ.kurihara S Q f ∅ = f (θ.meas S) := by
  let e : Empty ↪ ι := .ofIsEmpty
  rw [← Finset.map_empty e, ← t.kurihara_comp]
  obtain ⟨s, c, hs, h1, h2⟩ := (t.comp e.injective).isKurihara S le_rfl t.normRel.level nofun
  rw [form_eq_single c ∅ nofun nofun, mono_eq_prod, Fintype.prod_empty, mul_one] at h1
  have := h2 ∅
  rw [← h1, map_mul] at this
  simpa using (hs.mul_left_cancel this).symm

section kida
variable {θ' : System L.toSubgroup A} {Q' : κ → Marked p} {n : ℕ}

theorem Through.kida_form (t : θ.Through S Q f) (hL : L.toSubgroup ≤ K)
    (t' : θ'.Through S Q' (f.comp (push A (Cl.map hL le_rfl)).toRingHom)) (π : κ → ι)
    (hQ : ∀ k, ∃ g ∈ K.toSubgroup, Q' k = g • Q (π k)) (hP : ⋃ k, (Q' k).w.prime L = ⋃ i, (Q i).w.prime K)
    (hn : Fintype.card κ = Fintype.card ι * n) (hB : (p : B) = 0)
    (h : ∀ T, IsLevel K T → S ⊆ T → (p : Iwasawa A (Cl K.toSubgroup T)) ∣
      push A (Cl.map hL le_rfl) (θ'.meas T) - θ.meas T ^ n) :
    ∃ Z : Set (Place p), (∀ w ∈ Z, w ∉ S ∧ w.IsDeep K ∧ ∀ φ, w.IsFrob K φ → IsUnit (f (θ.euler S w φ))) ∧
      ∃ u : Bˣ, ∀ x y, f (push A (Cl.map hL le_rfl) (θ'.eul S Z)) *
        form (θ'.kurihara S Q' (f.comp (push A (Cl.map hL le_rfl)).toRingHom)) (x ∘ π) (y ∘ π) =
          u * form (θ.kurihara S Q f) x y ^ n := by
  obtain ⟨T, hT, k0, un, free⟩ := t.toKuriharaRichHypotheses.exists_free
    (t.normRel.level.union (isPrimeSet_iUnion fun i => (Q i).w)) Set.subset_union_left
  have k : S ⊆ T := Set.subset_union_left.trans k0
  obtain ⟨u, hu⟩ := (IsUnit.prod_univ_iff.2 t.simple).mul (θ.isUnit_eul f fun w hw => (un w hw).2)
  obtain ⟨v, hv⟩ := IsUnit.prod_univ_iff.2 t'.simple
  refine ⟨T \ (S ∪ ⋃ i, (Q i).w.prime K), fun w hw => ⟨hw.2 ∘ .inl, un w hw⟩, v⁻¹ * u ^ n, fun x y => ?_⟩
  obtain ⟨F, hF, -⟩ := (free Q t.deep mem_add t.inj).exists_arc hT k f x y
  have a := (t.isKurihara.lead t hT (fun i => k0 (mem_add i)) hF).pow n
  have b := t'.isKurihara.lead t' (hT.mono hL) (fun i => k0 (hP ▸ mem_add i)) (hF.norm hL t'.deep π hQ)
  have e := map_dvd F (h T hT k)
  rw [map_natCast, ← map_natCast PowerSeries.C, hB, map_zero, zero_dvd_iff, map_sub, sub_eq_zero, map_pow] at e
  rw [← hn, ← e, ← hu] at a
  rw [← hv, hP, mul_assoc] at b
  rw [Units.val_mul, mul_assoc, Units.eq_inv_mul_iff_mul_eq, Units.val_pow_eq_pow_val, ← mul_pow]
  exact b.unique a

theorem Through.kida (t : θ.Through S Q f) (hL : L.toSubgroup ≤ K)
    (t' : θ'.Through S Q' (f.comp (push A (Cl.map hL le_rfl)).toRingHom)) (π : κ → ι)
    (hQ : ∀ k, ∃ g ∈ K.toSubgroup, Q' k = g • Q (π k)) (hP : ⋃ k, (Q' k).w.prime L = ⋃ i, (Q i).w.prime K)
    (hn : Fintype.card κ = Fintype.card ι * n) (hB : (p : B) = 0)
    (h : ∀ T, IsLevel K T → S ⊆ T → (p : Iwasawa A (Cl K.toSubgroup T)) ∣
      push A (Cl.map hL le_rfl) (θ'.meas T) - θ.meas T ^ n) :
    ∃ c : B, (∀ J J', (∀ k, k ∈ J' ↔ π k ∈ J) → θ.kurihara S Q f J ^ n =
        c * θ'.kurihara S Q' (f.comp (push A (Cl.map hL le_rfl)).toRingHom) J') ∧
      ((∀ w ∉ S, w.IsDeep K → (∀ φ, w.IsFrob K φ → IsUnit (f (θ.euler S w φ))) →
        ∀ φ, w.IsFrob L φ → IsUnit (f (push A (Cl.map hL le_rfl) (θ'.euler S w φ)))) → IsUnit c) := by
  obtain ⟨Z, hZ, u, hu⟩ := t.kida_form hL t' π hQ hP hn hB h
  refine ⟨↑u⁻¹ * f (push A (Cl.map hL le_rfl) (θ'.eul S Z)), fun J J' hJ => ?_, fun k => (Units.isUnit _).mul
    (θ'.isUnit_eul (f.comp (push A (Cl.map hL le_rfl)).toRingHom) fun w hw => k w (hZ w hw).1 (hZ w hw).2.1 (hZ w hw).2.2)⟩
  have := hu (fun i => if i ∈ J then 1 else 0) fun i => if i ∈ J then 0 else 1
  simp only [Function.comp_def, ← hJ, form_indicator] at this
  rw [mul_assoc, this, Units.inv_mul_cancel_left]
end kida

theorem Through.dvd_kurihara (t : θ.Through S Q f) {q : Marked p} (hq : q.IsDeep K) (hS : q.w ∈ S) {δ : A}
    {P : Polynomial A} (hδ : f (algebraMap A _ δ) * f (of A (cl K S q.τ)) = 1)
    (h : ∀ T, IsLevel K T → S ⊆ T → IsFreeFamily p ![cl K T q.τ, cl K T q.φ] → θ.meas T ∈
      Ideal.span {algebraMap A _ δ * of A (cl K T q.τ) - 1, Polynomial.aeval (of A (cl K T q.φ)) P}) (J : Finset ι) :
    f (Polynomial.aeval (of A (cl K S q.φ)) P) ∣ θ.kurihara S Q f J := by
  obtain ⟨T, hT, k0, un, free⟩ := t.toKuriharaRichHypotheses.exists_free
    (t.normRel.level.union (isPrimeSet_iUnion fun i => (Q i).w)) Set.subset_union_left
  have k : S ⊆ T := Set.subset_union_left.trans k0
  have st := t.normRel.level.stable
  have free := free (fun o : Option ι => o.elim q Q) (Option.rec hq t.deep)
    (Option.forall.2 ⟨Or.inl hS, mem_add⟩) (by
      rintro (_ | i) (_ | j) g hg e <;> dsimp only [Option.elim] at e
      exacts [rfl, (t.notMem j (e ▸ st g hg _ hS)).elim, (t.notMem i ((st.smul_mem_iff hg).1 (e ▸ hS))).elim,
        congrArg some (t.inj i j g hg e)])
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.1 (h T hT k (Fin.forall_fin_two.2
    ⟨(free (.inl none)).imp fun π h => ⟨h.1, Fin.forall_fin_two.2 ⟨by simp, fun _ => h.2 (.inr none) (by simp)⟩⟩,
     (free (.inr none)).imp fun π h => ⟨h.1, Fin.forall_fin_two.2 ⟨fun _ => h.2 (.inl none) (by simp), by simp⟩⟩⟩))
  obtain ⟨F, hF, hτ, hφ⟩ := free.exists_arc hT k f (fun o => o.elim 0 fun i => if i ∈ J then 1 else 0)
    fun o => o.elim 0 fun i => if i ∈ J then 0 else 1
  have l := (t.isKurihara.lead t hT (fun i => k0 (mem_add i))
    ⟨hF.const, hF.alg, fun i => hF.tau (some i), fun i => hF.phi (some i)⟩).coeff
  have hτ := hτ none
  have hφ := hφ none
  simp only [Option.elim, map_zero, zero_mul, add_zero, sub_zero, mul_one, form_indicator] at hτ hφ l
  have e1 : F (algebraMap A _ δ * of A (cl K T q.τ) - 1) = 0 := by
    rw [map_sub, map_mul, hF.alg, hτ, ← map_mul, hδ]; simp
  have e2 : F (Polynomial.aeval (of A (cl K T q.φ)) P) = PowerSeries.C (f (Polynomial.aeval (of A (cl K S q.φ)) P)) := by
    simp only [Polynomial.aeval_def, Polynomial.hom_eval₂, hφ]
    congr 1; exact RingHom.ext hF.alg
  rw [← hab, map_add, map_mul, map_mul, e1, e2, mul_zero, zero_add, PowerSeries.coeff_mul_C] at l
  exact ((IsUnit.prod_univ_iff.2 t.simple).mul (θ.isUnit_eul f fun w hw => (un w hw).2)).dvd_mul_left.1
    (Dvd.intro_left _ l)

end ArtinSoluble.System
