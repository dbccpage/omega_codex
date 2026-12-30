import Gln.Functoriality.Statements.ArchimedeanParameters.CuspFormStatement
import Gln.Functoriality.Statements.ArchimedeanWeilGroups.SymmetricPowers
import Gln.Functoriality.Statements.ArchimedeanWeilGroups.MapToGaloisGroup
open NumberField Matrix Complex
noncomputable section
namespace ArchimedeanWeilGroup
theorem weilCheck : ArchimedeanLanglandsParameter.WeilCheck := fun _ _ τ x => WeilGroupStructure.mem_iff τ x
theorem nonVac : ArchimedeanLanglandsParameter.ArchimedeanDataExist := by
  intro F _ _
  refine ⟨fun τ ρ k => w6a _ ρ k, fun ι => exD ι, fun K _ _ _ τ w hw => ?_⟩
  have e : InfinitePlace.mk (w.embedding.comp (algebraMap F K)) = InfinitePlace.mk τ := by
    rw [← hw, ← InfinitePlace.comap_mk, InfinitePlace.mk_embedding]
  rcases InfinitePlace.mk_eq_iff.1 e with e' | e'
  · exact ⟨w.embedding, e', InfinitePlace.mk_embedding w⟩
  · refine ⟨ComplexEmbedding.conjugate w.embedding, RingHom.ext fun a => ?_, ?_⟩
    · exact RingHom.congr_fun e' a
    · rw [InfinitePlace.mk_conjugate_eq, InfinitePlace.mk_embedding]
end ArchimedeanWeilGroup
end
