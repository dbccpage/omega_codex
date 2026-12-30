import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.Layers.ChangeOfCoefficients
import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.Lefschetz.LayerDefs
import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.Lefschetz.TruncatedHomology
noncomputable section
namespace ArtinAllFields.Tr.IwasawaLayers
open ArtinSoluble Iwasawa IsLocalRing Function

section
variable {P S A : Type} [CommRing P] [CommRing S] [CommRing A] (π : P →+* S) (θ : P →+* A)
def Same (M : ModuleCat.{0} S) (X : ModuleCat.{0} A) : Prop := ∃ e : M ≃+ X, ∀ a x, e (π a • x) = θ a • e x
variable {π θ} {M N : ModuleCat.{0} S} {X Y : ModuleCat.{0} A} {J : ℕ → Ideal A}

theorem Same.kills (h : Same π θ M X) (hπ : Surjective π) (k : Kills J X) : Kills (fun m => ((J m).comap θ).map π) M := fun x => by
  obtain ⟨e, he⟩ := h
  refine (k (e x)).imp fun m H a ha => ?_
  obtain ⟨a, ha, rfl⟩ := (Ideal.mem_map_iff_of_surjective π hπ).1 ha
  rw [← e.map_eq_zero_iff, he, H _ ‹_›]

theorem Same.artinian (h : Same π θ M X) (k : Kills J X) (d : ∀ m y, ∃ x, y - θ x ∈ J m) (_ : IsArtinian A X) : IsArtinian S M := by
  obtain ⟨e, he⟩ := h
  let f (N : Submodule S M) : Submodule A X := ⟨N.toAddSubmonoid.map e, by
    rintro a _ ⟨x, hx, rfl⟩
    obtain ⟨m, H⟩ := k (e x)
    obtain ⟨b, hb⟩ := d m a
    exact ⟨π b • x, N.smul_mem _ hx, by rw [he, eq_comm, ← sub_eq_zero, ← sub_smul, H _ hb]⟩⟩
  exact (OrderEmbedding.ofMapLEIff f fun _ _ => Set.image_subset_image_iff e.injective).wellFoundedLT

theorem Same.coregular (h : Same π θ M X) (h' : Same π θ N Y) (hπ : Surjective π) {l : List P} (c : Coregular (l.map θ) X Y) :
    Coregular (l.map π) M N := by
  induction l generalizing M X with
  | nil =>
    obtain ⟨e, he⟩ := h; obtain ⟨e', he'⟩ := h'; obtain ⟨c⟩ := c
    exact ⟨((e.trans c.toAddEquiv).trans e'.symm).toLinearEquiv (hπ.forall.2 fun a x => e'.injective (by simp [he, he']))⟩
  | cons a l ih =>
    obtain ⟨e, he⟩ := h
    obtain ⟨s, X₁, u, inj, ex, c⟩ := c
    refine ⟨fun x => ?_, .of _ (LinearMap.ker (LinearMap.lsmul S M (π a))), Submodule.subtype _, Subtype.val_injective,
      LinearMap.exact_subtype_ker_map _, ih ?_ c⟩
    · obtain ⟨y, hy⟩ := s (e x); exact ⟨e.symm y, e.injective (by simpa [he] using hy)⟩
    choose f hf using fun x : LinearMap.ker (LinearMap.lsmul S M (π a)) => (ex (e x)).1 ((he a x).symm.trans (e.map_eq_zero_iff.2 x.2))
    refine ⟨.ofBijective (AddMonoidHom.mk' f fun x y => inj (by simp [hf]))
      ⟨fun x y h => by simpa [hf] using congrArg u h, fun y => ⟨⟨e.symm (u y), e.injective ?_⟩, inj (by simp [hf])⟩⟩, fun b x => inj ?_⟩
    · rw [LinearMap.lsmul_apply, he, e.apply_symm_apply, map_zero]; exact ex.apply_apply_eq_zero y
    · show u (f _) = u (_ • f _); simp [hf, he]

theorem comap_sup_le {J : Ideal A} (d : ∀ y, ∃ x, y - θ x ∈ J) (K : Ideal P) : (J ⊔ K.map θ).comap θ ≤ J.comap θ ⊔ K := by
  have := Ideal.comap_map_of_surjective' ((Ideal.Quotient.mk J).comp θ)
    (Ideal.Quotient.mk_surjective.forall.2 fun y => (d y).imp fun _ h => (Ideal.Quotient.eq.2 h).symm) K
  rw [← Ideal.map_map, ← Ideal.comap_comap, Ideal.comap_map_quotientMk, ← RingHom.comap_ker, Ideal.mk_ker, sup_comm K] at this
  exact this.le
end

section
variable {p : ℕ} {W R Λ Γ : Type} [CommRing W] [CommRing R] [CommGroup Λ] [CommGroup Γ] [TopologicalSpace Γ] {φ : W →+* R} (ν : Λ →* Γ)

variable (W) in
def ev : MonoidAlgebra W Λ →+* Iwasawa W Γ := MonoidAlgebra.liftNCRingHom (algebraMap _ _) ((of W).comp ν) fun _ _ => .all _ _
@[simp] theorem ev_single (t) (w : W) : ev W ν (.single t w) = algebraMap _ _ w * of W (ν t) := by simp [ev]

theorem map_surj (h : Surjective φ) : Surjective (MonoidAlgebra.mapRingHom Λ φ) := fun x => by
  induction x using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add _ _ a b => exact (MonoidAlgebra.mapRingHom Λ φ).range.add_mem a b
  | single t r => obtain ⟨r, rfl⟩ := h r; exact ⟨.single t r, by simp⟩

theorem finite_quot [Group.FG Λ] {I : Ideal (MonoidAlgebra R Λ)} (h : ∀ t, .single t 1 - 1 ∈ I.radical) : Module.Finite R (_ ⧸ I) := by
  suffices Algebra.IsIntegral R (_ ⧸ I) from Algebra.IsIntegral.finite
  refine ⟨Ideal.Quotient.mk_surjective.forall.2 fun x => MonoidAlgebra.induction_on (motive := fun x => IsIntegral R (Ideal.Quotient.mk I x)) x
    (fun t => ?_) (fun _ _ a b => a.add b) fun r _ a => a.smul r⟩
  obtain ⟨n, h⟩ := h t
  have : IsIntegral R (Ideal.Quotient.mk I (.single t 1 - 1)) := .of_pow n.succ_pos (by
    rw [pow_succ, ← map_pow, Ideal.Quotient.eq_zero_iff_mem.2 h, zero_mul]; exact isIntegral_zero)
  simpa using this.add isIntegral_one

variable [IsFiniteZpModule p Γ] [PComplete p W] [IsLocalRing W] {ν}
theorem ev_dense (d : DenseRange ν) (I : Ideal (Iwasawa W Γ)) (m : ℕ) (y) : ∃ x, y - ev W ν x ∈ I ⊔ maximalIdeal _ ^ m :=
  ((hasOpenTrivialSubgroup_maximalIdeal_pow m).mono le_sup_right).dense _ (fun w => ⟨.single 1 w, by simp⟩) (d.mono (Set.range_subset_iff.2 fun t => ⟨.single t 1, by simp⟩)) y

variable (φ ν) in
def van (I : Ideal (Iwasawa W Γ)) (m : ℕ) : Ideal (MonoidAlgebra R Λ) :=
  ((I ⊔ maximalIdeal _ ^ m).comap (ev W ν)).map (MonoidAlgebra.mapRingHom Λ φ)
theorem van_anti (I) : Antitone (van φ ν I) := fun _ _ h => Ideal.map_mono (Ideal.comap_mono (sup_le_sup_left (Ideal.pow_le_pow_right h) _))

theorem exists_cut [Group.FG Λ] [IsNoetherianRing W] (d : DenseRange ν) {I} {K : Ideal (MonoidAlgebra R Λ)}
    (h : maximalIdeal _ ≤ (I ⊔ (K.comap (MonoidAlgebra.mapRingHom Λ φ)).map (ev W ν)).radical) :
    ∃ 𝔞 : Ideal (MonoidAlgebra R Λ), (∀ e : ℕ, Module.Finite R (_ ⧸ 𝔞 ^ e)) ∧ ∀ m, 𝔞 ≤ van φ ν I m ⊔ K := by
  refine ⟨⨅ m, van φ ν I m ⊔ K, fun e => finite_quot fun t => ?_, iInf_le _⟩
  obtain ⟨n, h⟩ := h (of_mem_max (ν t))
  refine ⟨n * e, pow_mul (_ : MonoidAlgebra R Λ) n e ▸ Ideal.pow_mem_pow (Ideal.mem_iInf.2 fun m => ?_) e⟩
  have := Ideal.mem_map_of_mem (MonoidAlgebra.mapRingHom Λ φ) (x := (.single t 1 - 1) ^ n)
    (comap_sup_le (ev_dense d I m) (K.comap (MonoidAlgebra.mapRingHom Λ φ))
      (Ideal.mem_comap.2 (sup_le_sup_right (le_sup_left (a := I)) _ (by simpa using h))))
  rw [Ideal.map_sup, map_pow, map_sub, map_one, MonoidAlgebra.mapRingHom_single, map_one] at this
  exact sup_le_sup_left (α := Ideal (MonoidAlgebra R Λ)) Ideal.map_comap_le _ this
end

variable {p n k j : ℕ} [Fact p.Prime] {κ Λ R Γ : Type} [Field κ] [CharP κ p] [PerfectRing κ p] [CommGroup Λ] {σ : MulAut Λ} [CommRing R]
  {φ : WittVector p κ →+* R} [CommGroup Γ] [TopologicalSpace Γ]

theorem pow_eq_zero {W : Type} [CommRing W] {φ : W →+* R} (hφ : IsTrunc φ p j) (S : Type) [CommRing S] [Algebra R S] : (p : S) ^ j = 0 := by
  simpa using congrArg (algebraMap R S) (hφ.ker.ge (Ideal.mem_span_singleton_self _))

theorem exists_same {T : Tower p κ n σ} {ν : Λ →* Γ} {L I} (h : T.IsLayer φ k ν L I) (hφ : IsTrunc φ p j) :
    ∃ (E : _) (d : ℕ), IsFunctions φ L E ∧ ∀ i, i < d ∧ Subsingleton (T.H φ k i) ∨
      d ≤ i ∧ Same (MonoidAlgebra.mapRingHom Λ φ) (ev _ ν) (T.H φ k i) (tor E I (i - d)) := by
  obtain ⟨E, d, hE, lo, H⟩ := h
  refine ⟨E, d, hE, fun i => (lt_or_ge i d).imp (fun h => ⟨h, lo i h⟩) fun h => ⟨h, ?_⟩⟩
  specialize H (i - d)
  rw [Nat.sub_add_cancel h] at H
  suffices ∀ (M : ModuleCat.{0} (MonoidAlgebra R Λ)) (X : ModuleCat.{0} (Iwasawa (WittVector p κ) Γ)) (e : M ≃+ X),
      (∀ (b : κˣ) (t : Λ) (x : M), e (MonoidAlgebra.single t (φ (teich p κ b)) • x) =
        (algebraMap _ (Iwasawa (WittVector p κ) Γ) (teich p κ b) * of _ (ν t)) • e x) → Same (MonoidAlgebra.mapRingHom Λ φ) (ev _ ν) M X from
    H.elim (this _ _)
  clear H lo
  refine fun M X e he => ⟨e, fun a x => ?_⟩
  let G : AddSubmonoid (MonoidAlgebra (WittVector p κ) Λ) :=
    ⟨⟨{a | e (MonoidAlgebra.mapRingHom Λ φ a • x) = ev _ ν a • e x}, fun a b => by simp_all [add_smul]⟩, by simp⟩
  have nat (t w) (n : ℕ) : (.single t (w * p ^ n) : MonoidAlgebra (WittVector p κ) Λ) = p ^ n • .single t w := by
    rw [MonoidAlgebra.smul_single, nsmul_eq_mul', Nat.cast_pow]
  have z (x : M) : p ^ j • x = 0 := by rw [← Nat.cast_smul_eq_nsmul (MonoidAlgebra R Λ), Nat.cast_pow, pow_eq_zero hφ, zero_smul]
  have z' : ∀ x : X, p ^ j • x = 0 := e.surjective.forall.2 fun x => by rw [← map_nsmul, z, map_zero]
  show a ∈ G
  refine MonoidAlgebra.induction_linear a G.zero_mem (fun _ _ => G.add_mem) fun t w => ?_
  obtain ⟨c, hc⟩ := (pow_dvd_pow _ j.le_succ).trans (w.dvd_sub_sum_teichmuller_iterateFrobeniusEquiv_coeff j)
  have te (b : κ) : .single t (WittVector.teichmuller p b) ∈ G := by
    rcases eq_or_ne b 0 with rfl | ne
    · simp
    · simpa [G, teich] using he (.mk0 b ne) t x
  show w ∈ G.comap (MonoidAlgebra.singleAddHom t)
  rw [sub_eq_iff_eq_add.1 hc, mul_comm]
  refine add_mem ?_ (sum_mem fun i _ => ?_) <;> rw [AddSubmonoid.mem_comap, MonoidAlgebra.singleAddHom_apply, nat]
  · show e _ = _; rw [map_nsmul, map_nsmul, smul_assoc, smul_assoc, z, z', map_zero]
  · exact nsmul_mem (te _) _

end ArtinAllFields.Tr.IwasawaLayers
